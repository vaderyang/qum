/* Reproduce the two FrodoKEM draws from each 48-byte NIST KAT seed. */
#include "rng.h"

int main(void) {
    unsigned char entropy[48], seed[112], coins[96];
    size_t read;
    while ((read = fread(entropy, 1, sizeof(entropy), stdin)) == sizeof(entropy)) {
        randombytes_init(entropy, NULL, 256);
        if (randombytes(seed, sizeof(seed)) || randombytes(coins, sizeof(coins)) ||
            fwrite(seed, 1, sizeof(seed), stdout) != sizeof(seed) ||
            fwrite(coins, 1, sizeof(coins), stdout) != sizeof(coins)) {
            return 1;
        }
    }
    return read != 0 || ferror(stdin) || fflush(stdout) != 0;
}
