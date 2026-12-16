#![forbid(unsafe_code)]

use qum::{
    Error,
    keys::{
        Algorithm, MAX_PUBLIC_FILE_LEN, MAX_SECRET_FILE_LEN, Protection, PublicKey, SecretKey,
        secret_parameters,
    },
    v3::{self, Policy, Staging},
};
use std::{
    env,
    fs::{self, File, OpenOptions},
    io::{self, Read, Seek, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};
#[cfg(unix)]
use zeroize::Zeroize;
use zeroize::Zeroizing;

type CliResult<T> = Result<T, Box<dyn std::error::Error>>;
const MAX_PASSPHRASE_LEN: usize = 1024;
const PASSPHRASE_LENGTH_ERROR: &str = "passphrase must contain 1 to 1024 bytes";
const USAGE: &str = "Usage:
  qum --version
  qum keygen [--alg xwing|mlkem1024] [--sign [SIGN_ALG]] [--passphrase-file FILE] NAME
  qum encrypt -r PUBLIC [-r PUBLIC ...] [--sign SECRET] [--passphrase-file FILE] IN OUT
  qum decrypt [--require-signer PUBLIC] [--allow-v2] [--passphrase-file FILE] SECRET IN OUT
  qum import-v2 [--passphrase-file FILE] RAW-SECRET NAME
  qum import-v2-public RAW-PUBLIC QPK
  qum reprotect [--passphrase-file OLD] [--new-passphrase-file NEW] SECRET
Use - for payload stdin or stdout. Key generation writes NAME.sec and NAME.pub.
With --sign, it also writes NAME.sign.sec and NAME.sign.pub (default mldsa87).
SIGN_ALG: mldsa65, mldsa87, slhdsa128s, slhdsa192s, slhdsa256s, mldsa87+slhdsa256s.";

// The CLI combines filesystem, terminal, and crate errors at its process boundary.
macro_rules! checked {
    ($e:expr) => {
        match $e {
            Ok(x) => x,
            Err(e) => return Err(e.into()),
        }
    };
}

#[derive(Default)]
struct Options {
    new_password: Option<String>,
    files: Vec<String>,
    recipients: Vec<String>,
    alg: Option<String>,
    sign: Option<String>,
    signing_algorithm: Option<Algorithm>,
    pin: Option<String>,
    password: Option<String>,
    allow_v2: bool,
}

fn signing_algorithm(name: &str) -> Option<Algorithm> {
    match name {
        "mldsa65" => Some(Algorithm::MlDsa65),
        "mldsa87" => Some(Algorithm::MlDsa87),
        "slhdsa128s" => Some(Algorithm::SlhDsaShake128s),
        "slhdsa192s" => Some(Algorithm::SlhDsaShake192s),
        "slhdsa256s" => Some(Algorithm::SlhDsaShake256s),
        "mldsa87+slhdsa256s" => Some(Algorithm::MlDsa87SlhDsaShake256s),
        _ => None,
    }
}

fn options(cmd: &str, args: &[String]) -> CliResult<Options> {
    let mut opts = Options::default();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--" {
            opts.files.extend_from_slice(&args[i + 1..]);
            break;
        }
        if a == "--allow-v2" && cmd == "decrypt" && !opts.allow_v2 {
            opts.allow_v2 = true;
            i += 1;
            continue;
        }
        if a == "--sign" && cmd == "keygen" && opts.signing_algorithm.is_none() {
            let alg = args.get(i + 1).and_then(|name| signing_algorithm(name));
            opts.signing_algorithm = Some(alg.unwrap_or(Algorithm::DEFAULT_SIGNING));
            i += 1 + usize::from(alg.is_some());
            continue;
        }
        if a == "-" || !a.starts_with('-') {
            opts.files.push(a.to_owned());
            i += 1;
            continue;
        }
        let Some(arg) = args.get(i + 1) else {
            return Err(USAGE.into());
        };
        match (cmd, a) {
            ("keygen", "--alg") if opts.alg.is_none() => opts.alg = Some(arg.clone()),
            ("encrypt", "--sign") if opts.sign.is_none() => opts.sign = Some(arg.clone()),
            ("encrypt", "-r") if opts.recipients.len() < 32 => opts.recipients.push(arg.clone()),
            ("decrypt", "--require-signer") if opts.pin.is_none() => opts.pin = Some(arg.clone()),
            ("reprotect", "--new-passphrase-file") if opts.new_password.is_none() => {
                opts.new_password = Some(arg.clone())
            }
            ("keygen" | "import-v2" | "encrypt" | "decrypt" | "reprotect", "--passphrase-file")
                if opts.password.is_none() =>
            {
                opts.password = Some(arg.clone())
            }
            _ => return Err(USAGE.into()),
        }
        i += 2;
    }
    Ok(opts)
}

#[cfg(unix)]
fn private_file(path: &Path) -> io::Result<File> {
    let mut open = OpenOptions::new();
    open.read(true).write(true).create_new(true);
    std::os::unix::fs::OpenOptionsExt::mode(&mut open, 0o600);
    open.open(path)
}

// Windows PowerShell exposes the FileStream constructor that installs a DACL
// atomically with CreateNew. The file is still empty when the handle is reopened.
#[cfg(windows)]
fn private_file(path: &Path) -> io::Result<File> {
    const CREATE: &str = r#"
$ErrorActionPreference='Stop'
$sid=[System.Security.Principal.WindowsIdentity]::GetCurrent().User
$acl=New-Object System.Security.AccessControl.FileSecurity
$acl.SetAccessRuleProtection($true,$false)
$acl.SetOwner($sid)
$acl.AddAccessRule([System.Security.AccessControl.FileSystemAccessRule]::new($sid,'FullControl','Allow'))
$f=[System.IO.FileStream]::new($env:QUM_PRIVATE_OUTPUT,[System.IO.FileMode]::CreateNew,
    [System.Security.AccessControl.FileSystemRights]::FullControl,[System.IO.FileShare]::None,
    4096,[System.IO.FileOptions]::None,$acl)
$f.Dispose()
"#;
    let created = std::process::Command::new("powershell.exe")
        .args(["-NoProfile", "-NonInteractive", "-Command", CREATE])
        .env("QUM_PRIVATE_OUTPUT", path)
        .output();
    let result = match created {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if !result.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&result.stderr).into_owned(),
        ));
    }
    match OpenOptions::new().read(true).write(true).open(path) {
        Ok(file) => Ok(file),
        Err(e) => {
            let _ = fs::remove_file(path);
            Err(e)
        }
    }
}
#[cfg(not(any(unix, windows)))]
fn private_file(_: &Path) -> io::Result<File> {
    Err(io::ErrorKind::Unsupported.into())
}

fn limited(path: &Path, max: usize) -> CliResult<Zeroizing<Vec<u8>>> {
    read_limited(checked!(File::open(path)), max)
}

fn read_limited(mut input: impl Read, max: usize) -> CliResult<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(vec![0; max + 1]);
    let mut len = 0;
    while len <= max {
        match input.read(&mut bytes[len..]) {
            Ok(0) => {
                bytes.truncate(len);
                return Ok(bytes);
            }
            Ok(n) => len += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e.into()),
        }
    }
    Err("input exceeds its format limit".into())
}

#[cfg(unix)]
fn read_passphrase_line(mut input: impl Read) -> CliResult<Zeroizing<Vec<u8>>> {
    // Allow one extra byte for a CR before LF. Drain the rest of an
    // overlong line into the same zeroizing byte while echo is still off.
    let mut bytes = Zeroizing::new(Vec::with_capacity(MAX_PASSPHRASE_LEN + 1));
    let mut byte = Zeroizing::new([0]);
    let mut overlong = false;
    loop {
        match input.read_exact(&mut *byte) {
            Ok(()) if byte[0] == b'\n' => {
                if bytes.ends_with(b"\r") {
                    let len = bytes.len() - 1;
                    bytes[len..].zeroize();
                    bytes.truncate(len);
                }
                break;
            }
            Ok(()) if bytes.len() <= MAX_PASSPHRASE_LEN => bytes.push(byte[0]),
            Ok(()) => overlong = true,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => break,
            Err(e) => return Err(e.into()),
        }
    }
    if overlong || bytes.len() > MAX_PASSPHRASE_LEN {
        return Err(PASSPHRASE_LENGTH_ERROR.into());
    }
    checked!(std::str::from_utf8(&bytes));
    Ok(bytes)
}

#[cfg(unix)]
fn prompt() -> CliResult<Zeroizing<Vec<u8>>> {
    use std::process::{Command, Stdio};
    struct Echo(File, String);
    impl Drop for Echo {
        fn drop(&mut self) {
            if let Ok(tty) = self.0.try_clone() {
                let _ = Command::new("stty")
                    .arg(&self.1)
                    .stdin(Stdio::from(tty))
                    .status();
            }
        }
    }
    let mut tty = checked!(OpenOptions::new().read(true).write(true).open("/dev/tty"));
    let original = checked!(
        Command::new("stty")
            .arg("-g")
            .stdin(checked!(tty.try_clone()))
            .output()
    );
    if !original.status.success() {
        return Err("cannot read terminal settings".into());
    }
    let original = checked!(String::from_utf8(original.stdout))
        .trim()
        .to_owned();
    let restore = Echo(checked!(tty.try_clone()), original);
    if !checked!(
        Command::new("stty")
            .arg("-echo")
            .stdin(checked!(tty.try_clone()))
            .status()
    )
    .success()
    {
        return Err("cannot disable terminal echo".into());
    }
    checked!(tty.write_all(b"Passphrase: "));
    checked!(tty.flush());
    let bytes = read_passphrase_line(&tty);
    drop(restore);
    checked!(tty.write_all(b"\n"));
    bytes
}

#[cfg(windows)]
fn prompt() -> CliResult<Zeroizing<Vec<u8>>> {
    use std::process::{Command, Stdio};

    const READ: &str = r#"
$ErrorActionPreference='Stop'
[Console]::Error.Write('Passphrase: ')
$value=New-Object System.Security.SecureString
$p=[IntPtr]::Zero
$chars=$null
$bytes=$null
try {
    while ($true) {
        $k=[Console]::ReadKey($true)
        if ($k.Key -eq 'Enter') {break}
        if ($k.Key -eq 'Backspace') {if($value.Length -gt 0){$value.RemoveAt($value.Length-1)}}
        elseif ($k.KeyChar -ne [char]0) {$value.AppendChar($k.KeyChar)}
        if ($value.Length -gt 1024) {exit 1}
    }
    [Console]::Error.WriteLine()
    $p=[Runtime.InteropServices.Marshal]::SecureStringToBSTR($value)
    $chars=[char[]]::new($value.Length)
    [Runtime.InteropServices.Marshal]::Copy($p,$chars,0,$chars.Length)
    $bytes=[Text.Encoding]::UTF8.GetBytes($chars)
    [Console]::OpenStandardOutput().Write($bytes,0,$bytes.Length)
} finally {
    if ($null -ne $bytes) {[Array]::Clear($bytes,0,$bytes.Length)}
    if ($null -ne $chars) {[Array]::Clear($chars,0,$chars.Length)}
    if ($p -ne [IntPtr]::Zero) {[Runtime.InteropServices.Marshal]::ZeroFreeBSTR($p)}
    $value.Dispose()
}
"#;
    // Give ReadKey the console input handle even when stdin carries payload.
    let console = checked!(File::open("CONIN$"));
    let mut child = checked!(
        Command::new("powershell.exe")
            .args(["-NoProfile", "-Command", READ])
            .stdin(Stdio::from(console))
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
    );
    let stdout = child.stdout.take().expect("PowerShell stdout pipe");
    let bytes = read_limited(stdout, MAX_PASSPHRASE_LEN);
    if !checked!(child.wait()).success() {
        return Err("cannot read passphrase from the console".into());
    }
    bytes
}
#[cfg(not(any(unix, windows)))]
fn prompt() -> CliResult<Zeroizing<Vec<u8>>> {
    Err("use --passphrase-file on this platform".into())
}

fn read_password(path: Option<&str>) -> CliResult<Zeroizing<Vec<u8>>> {
    let bytes = match path {
        Some(p) => checked!(limited(Path::new(p), MAX_PASSPHRASE_LEN)),
        None => checked!(prompt()),
    };
    if bytes.is_empty() || bytes.len() > MAX_PASSPHRASE_LEN {
        return Err(PASSPHRASE_LENGTH_ERROR.into());
    }
    Ok(bytes)
}

fn public(path: &str) -> CliResult<PublicKey> {
    let bytes = checked!(limited(Path::new(path), MAX_PUBLIC_FILE_LEN));
    Ok(checked!(PublicKey::parse(&bytes)))
}

fn secret(path: &str, opts: &Options, legacy: bool) -> CliResult<SecretKey> {
    let bytes = checked!(limited(Path::new(path), MAX_SECRET_FILE_LEN));
    if legacy && bytes.len() == 32 && !bytes.starts_with(b"QSK\x01") {
        return Ok(checked!(SecretKey::import_v2(&bytes)));
    }
    unlock(&bytes, opts).map(|(sk, _)| sk)
}

fn unlock(bytes: &[u8], opts: &Options) -> CliResult<(SecretKey, Protection)> {
    let (_, protection) = checked!(secret_parameters(bytes));
    let password = checked!(read_password(opts.password.as_deref()));
    let sk = checked!(SecretKey::unlock(bytes, &password));
    Ok((sk, protection))
}

fn pair_files(
    name: &str,
    sk: &SecretKey,
    pass: &[u8],
    created: &mut Vec<PathBuf>,
) -> CliResult<()> {
    let locked = checked!(sk.lock(pass, Protection::default()));
    for (suffix, bytes) in [
        ("sec", locked.as_slice()),
        ("pub", sk.public_key().as_bytes()),
    ] {
        let path = PathBuf::from(format!("{name}.{suffix}"));
        let mut file = checked!(private_file(&path));
        created.push(path);
        checked!(file.write_all(bytes));
        checked!(file.sync_all());
    }
    Ok(())
}

fn keygen(opts: &Options, import: bool) -> CliResult<()> {
    let (name, seed) = match (&opts.files[..], import) {
        ([name], false) => (name, None),
        ([seed, name], true) => (name, Some(seed)),
        _ => return Err(USAGE.into()),
    };
    let alg = match opts.alg.as_deref().unwrap_or("xwing") {
        "xwing" => Algorithm::XWing,
        "mlkem1024" => Algorithm::MlKem1024,
        _ => return Err(USAGE.into()),
    };
    let pass = checked!(read_password(opts.password.as_deref()));
    let sk = match seed {
        Some(path) => checked!(SecretKey::import_v2(&checked!(limited(
            Path::new(path),
            32
        )))),
        None => checked!(SecretKey::generate(alg)),
    };
    let mut created = Vec::new();
    let result = (|| -> CliResult<()> {
        checked!(pair_files(name, &sk, &pass, &mut created));
        if let Some(alg) = opts.signing_algorithm {
            let signing = checked!(SecretKey::generate(alg));
            checked!(pair_files(
                &format!("{name}.sign"),
                &signing,
                &pass,
                &mut created
            ));
        }
        Ok(())
    })();
    if result.is_err() {
        for path in created {
            let _ = fs::remove_file(path);
        }
    }
    result
}

fn input(path: &str) -> CliResult<Box<dyn Read>> {
    if path == "-" {
        Ok(Box::new(io::stdin()))
    } else {
        Ok(Box::new(checked!(File::open(path))))
    }
}

struct Stage {
    file: File,
    temp: Option<PathBuf>,
    destination: Option<PathBuf>,
}
impl Stage {
    fn new(out: &str) -> CliResult<Self> {
        let destination = if out == "-" {
            None
        } else {
            Some(PathBuf::from(out))
        };
        let temp = match &destination {
            Some(path) => {
                if checked!(path.try_exists()) {
                    return Err(io::Error::from(io::ErrorKind::AlreadyExists).into());
                }
                PathBuf::from(format!("{out}.partial"))
            }
            None => {
                let nonce = checked!(getrandom::u64());
                PathBuf::from(format!(".qum-stdout-{nonce:016x}.partial"))
            }
        };
        let file = checked!(private_file(&temp));
        Ok(Self {
            file,
            temp: Some(temp),
            destination,
        })
    }
}
impl Stage {
    fn discard(&mut self) {
        if let Some(path) = self.temp.take() {
            let _ = fs::remove_file(path);
        }
    }
}
impl Drop for Stage {
    fn drop(&mut self) {
        self.discard();
    }
}
impl Staging for Stage {
    fn stage(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.file.write_all(bytes).map_err(Error::Io)
    }
    fn flush(&mut self) -> Result<(), Error> {
        self.file.sync_all().map_err(Error::Io)
    }
    fn commit(&mut self) -> Result<(), Error> {
        if let Some(path) = &self.destination {
            // link creates the final name atomically and fails if another writer won.
            match &self.temp {
                Some(temp) => fs::hard_link(temp, path).map_err(Error::Io),
                None => Err(Error::Format),
            }
        } else {
            if let Err(e) = self.file.rewind() {
                return Err(Error::Io(e));
            }
            let mut stdout = io::stdout().lock();
            if let Err(e) = io::copy(&mut self.file, &mut stdout) {
                return Err(Error::Io(e));
            }
            stdout.flush().map_err(Error::Io)
        }
    }
    fn abort(&mut self) {
        self.discard();
    }
}

fn encrypt(opts: &Options) -> CliResult<()> {
    let [source, destination] = &opts.files[..] else {
        return Err(USAGE.into());
    };
    if opts.recipients.is_empty() {
        return Err(USAGE.into());
    }
    let mut keys = Vec::new();
    for path in &opts.recipients {
        keys.push(checked!(public(path)));
    }
    let signer = match &opts.sign {
        Some(s) => Some(checked!(secret(s, opts, false))),
        None => None,
    };
    let mut reader = v3::Reader(checked!(input(source)));
    if destination == "-" {
        checked!(v3::encrypt(
            &keys,
            signer.as_ref(),
            &mut reader,
            &mut v3::Writer(io::stdout().lock())
        ));
    } else {
        let mut staging = checked!(Stage::new(destination));
        checked!(v3::encrypt(
            &keys,
            signer.as_ref(),
            &mut reader,
            &mut v3::Writer(&mut staging.file)
        ));
        checked!(staging.flush());
        checked!(staging.commit());
    }
    Ok(())
}

fn decrypt(opts: &Options) -> CliResult<()> {
    let [key, source, destination] = &opts.files[..] else {
        return Err(USAGE.into());
    };
    let mut policy = if let Some(pin) = &opts.pin {
        let pk = checked!(public(pin));
        if pk.algorithm().signature_len().is_none() {
            return Err(Error::InvalidKey.into());
        }
        Policy::require_sender(vec![pk])
    } else {
        Policy::default()
    };
    if opts.allow_v2 {
        policy.minimum_version = 2;
    }
    let sk = checked!(secret(key, opts, opts.allow_v2));
    let mut reader = v3::Reader(checked!(input(source)));
    let mut staging = checked!(Stage::new(destination));
    match checked!(v3::decrypt_staged(&sk, &policy, &mut reader, &mut staging)) {
        v3::Sender::Unsigned => eprintln!("Unsigned envelope"),
        v3::Sender::Verified(fp) => {
            let signer: String = fp.iter().map(|byte| format!("{byte:02x}")).collect();
            eprintln!("Verified sender {signer}");
        }
    }
    Ok(())
}

fn reprotect_metadata(path: &Path) -> CliResult<fs::Metadata> {
    let metadata = checked!(fs::symlink_metadata(path));
    checked!(check_reprotect_metadata(&metadata));
    Ok(metadata)
}

fn check_reprotect_metadata(metadata: &fs::Metadata) -> CliResult<()> {
    if metadata.file_type().is_symlink() {
        return Err("cannot reprotect a symbolic link".into());
    }
    if !metadata.is_file() {
        return Err("cannot reprotect a non-regular file".into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if metadata.nlink() > 1 {
            return Err("cannot reprotect a key file with multiple hard links".into());
        }
    }
    Ok(())
}

fn check_reprotect_identity(opened: &fs::Metadata, named: &fs::Metadata) -> CliResult<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if (opened.dev(), opened.ino()) != (named.dev(), named.ino()) {
            return Err("key file changed during reprotect".into());
        }
    }
    #[cfg(not(unix))]
    let _ = (opened, named);
    Ok(())
}

fn check_reprotect_path(file: &File, path: &Path) -> CliResult<()> {
    let opened = checked!(file.metadata());
    checked!(check_reprotect_metadata(&opened));
    let named = checked!(reprotect_metadata(path));
    check_reprotect_identity(&opened, &named)
}

fn reprotect(opts: &Options) -> CliResult<()> {
    let [path] = &opts.files[..] else {
        return Err(USAGE.into());
    };
    let name = PathBuf::from(format!("{path}.partial"));
    let path = Path::new(path);
    let named = checked!(reprotect_metadata(path));
    let original = checked!(File::open(path));
    let opened = checked!(original.metadata());
    checked!(check_reprotect_metadata(&opened));
    checked!(check_reprotect_identity(&opened, &named));
    let mut private = Stage {
        file: checked!(private_file(&name)),
        temp: Some(name.clone()),
        destination: None,
    };
    let bytes = checked!(read_limited(&original, MAX_SECRET_FILE_LEN));
    let (sk, protection) = checked!(unlock(&bytes, opts));
    let password = checked!(read_password(opts.new_password.as_deref()));
    let wrapped = checked!(sk.lock(&password, protection));
    checked!(private.stage(&wrapped));
    checked!(private.flush());
    checked!(check_reprotect_path(&private.file, &name));
    checked!(check_reprotect_path(&original, path));
    checked!(fs::rename(&name, path));
    private.temp = None;
    checked!(check_reprotect_path(&private.file, path));
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if checked!(original.metadata()).nlink() != 0 {
            return Err("original key file still has a link after reprotect".into());
        }
    }
    Ok(())
}

fn import_public(opts: &Options) -> CliResult<()> {
    let [source, destination] = &opts.files[..] else {
        return Err(USAGE.into());
    };
    let raw = checked!(limited(Path::new(source), 1216));
    let pk = checked!(PublicKey::import_v2(&raw));
    let mut staging = checked!(Stage::new(destination));
    checked!(staging.stage(pk.as_bytes()));
    checked!(staging.flush());
    checked!(staging.commit());
    Ok(())
}

fn run(args: &[String]) -> CliResult<()> {
    let Some((cmd, rest)) = args.split_first() else {
        return Err(USAGE.into());
    };
    let opts = checked!(options(cmd, rest));
    match cmd.as_str() {
        "--version" if rest.is_empty() => {
            println!(concat!("qum ", env!("CARGO_PKG_VERSION")));
            Ok(())
        }
        "reprotect" => reprotect(&opts),
        "import-v2-public" => import_public(&opts),
        "keygen" => keygen(&opts, false),
        "import-v2" => keygen(&opts, true),
        "encrypt" => encrypt(&opts),
        "decrypt" => decrypt(&opts),
        _ => Err(USAGE.into()),
    }
}
fn main() -> ExitCode {
    match run(&env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("qum: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn passphrase_line_strips_ending_and_drains_overflow() {
        let max = vec![b'x'; MAX_PASSPHRASE_LEN];
        let line = [&max[..], b"\r\n"].concat();
        assert_eq!(*read_passphrase_line(&line[..]).unwrap(), max);
        assert_eq!(&*read_passphrase_line(&b"pass\r"[..]).unwrap(), b"pass\r");
        assert_eq!(&*read_passphrase_line(&b"\n"[..]).unwrap(), b"");

        let long = [&max[..], b"toolong\nnext\n"].concat();
        let mut input = &long[..];
        assert!(read_passphrase_line(&mut input).is_err());
        assert_eq!(input, b"next\n");
    }
}
