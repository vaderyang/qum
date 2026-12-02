use super::*;

#[test]
fn every_compatible_stanza_is_checked_and_exactly_one_match_opens() {
    let keys: Vec<_> = (1..=4)
        .map(|i| SecretKey::from_seed(Algorithm::XWing, &[i; 32]).unwrap())
        .collect();
    let recipients: Vec<_> = keys[..3].iter().map(|sk| sk.public_key().clone()).collect();
    let coins = [[1; 64], [2; 64], [3; 64]];
    let policy = Policy::default();
    let (wire, key) = seal_header(&recipients, None, &[3; 32], &[8; 32], &coins).unwrap();
    let shape = layout(&wire, &policy).unwrap();
    for (i, sk) in keys.iter().enumerate() {
        let selected = scan(sk, &wire, &shape);
        assert_eq!(selected.matches, u8::from(i < 3));
        if i < 3 {
            assert_eq!(selected.index, i as u8);
            assert_eq!(
                key.payload,
                open_header(sk, &wire, &policy).unwrap().payload
            );
        } else {
            assert!(open_header(sk, &wire, &policy).is_err());
        }
    }
    // An encoder with the file key can produce two separately authentic wraps for one recipient.
    let duplicate = [
        recipients[0].clone(),
        recipients[0].clone(),
        recipients[2].clone(),
    ];
    let (malformed, _) =
        complete_header(wire[..PREAMBLE].to_vec(), &duplicate, &[3; 32], &coins).unwrap();
    let bad_shape = layout(&malformed, &policy).unwrap();
    assert_eq!(scan(&keys[0], &malformed, &bad_shape).matches, 2);
    assert!(open_header(&keys[0], &malformed, &policy).is_err());
    // The third key has one good wrap but the sealed audience contains duplicates.
    assert_eq!(scan(&keys[2], &malformed, &bad_shape).matches, 1);
    assert!(open_header(&keys[2], &malformed, &policy).is_err());
    assert!(seal_header(&duplicate, None, &[3; 32], &[8; 32], &coins).is_err());
}

#[test]
fn public_width_masks() {
    for i in 0..256 {
        assert_eq!(zero_mask(i as u8), if i == 0 { 255 } else { 0 });
    }
    let mut selected = [0xa5; 32];
    let candidate = [0x6c; 32];
    select_key(&mut selected, &candidate, 0);
    assert_eq!(selected, [0xa5; 32]);
    select_key(&mut selected, &candidate, 255);
    assert_eq!(selected, candidate);
    let fp = [0x37; 64];
    let other = [0x22; 64];
    let mut audience = Vec::new();
    audience.extend(other);
    audience.extend(fp);
    audience.extend([0x11; 64]);
    for i in 0..3 {
        assert_eq!(
            audience_mask(&audience, 3, i, &fp),
            if i == 1 { 255 } else { 0 }
        );
    }
    audience[128..].copy_from_slice(&other);
    assert_eq!(audience_mask(&audience, 3, 1, &fp), 0);
}
