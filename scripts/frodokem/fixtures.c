/* Generate QUM's seeded fixtures with the independently built FrodoKEM C code. */
#include <stddef.h>
#include <stdio.h>
#include <string.h>

#include "api_frodo1344.h"

static unsigned char seed[112], coins[96];
static unsigned int draw;

int randombytes(unsigned char *out, unsigned long long length) {
    if (draw == 0 && length == sizeof(seed)) {
        memcpy(out, seed, sizeof(seed));
    } else if (draw == 1 && length == sizeof(coins)) {
        memcpy(out, coins, sizeof(coins));
    } else {
        return 1;
    }
    ++draw;
    return 0;
}

int main(void) {
    unsigned char pk[CRYPTO_PUBLICKEYBYTES], sk[CRYPTO_SECRETKEYBYTES];
    unsigned char ct[CRYPTO_CIPHERTEXTBYTES], ss[CRYPTO_BYTES], opened[CRYPTO_BYTES];
    const size_t offsets[] = {21503, 21631, 21695};

    if (fread(seed, 1, sizeof(seed), stdin) != sizeof(seed) ||
        fread(coins, 1, sizeof(coins), stdin) != sizeof(coins) || getchar() != EOF ||
        crypto_kem_keypair_Frodo1344(pk, sk) || crypto_kem_enc_Frodo1344(ct, ss, pk) ||
        draw != 2 || crypto_kem_dec_Frodo1344(opened, ct, sk) ||
        memcmp(opened, ss, sizeof(ss))) {
        return 1;
    }
    if (fwrite(seed, 1, sizeof(seed), stdout) != sizeof(seed) ||
        fwrite(coins, 1, sizeof(coins), stdout) != sizeof(coins) ||
        fwrite(pk, 1, sizeof(pk), stdout) != sizeof(pk) ||
        fwrite(sk, 1, sizeof(sk), stdout) != sizeof(sk) ||
        fwrite(ct, 1, sizeof(ct), stdout) != sizeof(ct) ||
        fwrite(ss, 1, sizeof(ss), stdout) != sizeof(ss)) {
        return 1;
    }
    for (size_t i = 0; i < sizeof(offsets) / sizeof(offsets[0]); ++i) {
        ct[offsets[i]] ^= 1;
        if (crypto_kem_dec_Frodo1344(opened, ct, sk) || !memcmp(opened, ss, sizeof(ss)) ||
            fwrite(opened, 1, sizeof(opened), stdout) != sizeof(opened)) {
            return 1;
        }
        ct[offsets[i]] ^= 1;
    }
    return fflush(stdout) != 0;
}
