#include <stddef.h>
#include <stdlib.h>
#include <valgrind/memcheck.h>

/* These two hooks are used by the harness at API/test boundaries. */
void ct_secret(const void *p, size_t n) { VALGRIND_MAKE_MEM_UNDEFINED(p, n); }
void ct_public(const void *p, size_t n) { VALGRIND_MAKE_MEM_DEFINED(p, n); }

/* The harness calls this through the registered library hook. Check POLICY.md
 * against the observed release widths and counts independently of harness marks. */
static size_t rho_count, ek768_count, ek1024_count, verdict_count;
static size_t frodo_seed_a, frodo_pk, frodo_ct;
static size_t dsa_attempts, dsa_accepted, dsa_hint_rows;
static const void *slh_randomizer;
static size_t slh_width, slh_count;
static size_t v3_ml_rows;
static int v3_slh;
void qum_ct_declassify(const void *p, size_t n) {
    const unsigned char *bytes = p;
    if ((v3_slh && dsa_hint_rows == v3_ml_rows) || (!v3_slh && slh_randomizer != NULL)) {
        if ((!v3_slh && p != slh_randomizer) || n != slh_width || slh_count != 0) abort();
        slh_randomizer = p;
        VALGRIND_MAKE_MEM_DEFINED(p, n);
        slh_count++;
        return;
    }
    VALGRIND_MAKE_MEM_DEFINED(p, n);
    if (n == 32) rho_count++;
    else if (n == 1184) ek768_count++;
    else if (n == 1568) ek1024_count++;
    else if (n == 16) frodo_seed_a++;
    else if (n == 21520) frodo_pk++;
    else if (n == 21696) frodo_ct++;
    else if (n == 1 && bytes[0] <= 1) verdict_count++;
    else if (n == 2 && bytes[0] <= 1 && bytes[1] <= 1 &&
             bytes[0] + bytes[1] <= 1 && dsa_accepted == 0) {
        dsa_attempts++;
        dsa_accepted += bytes[0];
    }
    else if (n == 256 && dsa_accepted == 1) dsa_hint_rows++;
    else abort();
}

void ct_check_releases(size_t rho, size_t ek768, size_t ek1024, size_t verdict) {
    if (rho_count != rho || ek768_count != ek768 ||
        ek1024_count != ek1024 || verdict_count != verdict ||
        dsa_attempts != 0 || dsa_hint_rows != 0 ||
        frodo_seed_a != 0 || frodo_pk != 0 || frodo_ct != 0) abort();
    rho_count = ek768_count = ek1024_count = verdict_count = 0;
}

void ct_check_frodo_releases(size_t seed_a, size_t pk, size_t ct) {
    if (frodo_seed_a != seed_a || frodo_pk != pk || frodo_ct != ct) abort();
    frodo_seed_a = frodo_pk = frodo_ct = 0;
    ct_check_releases(0, 0, 0, 0);
}

void ct_check_dsa_sign(size_t k) {
    if (rho_count != 1 || ek768_count != 0 || ek1024_count != 0 || verdict_count != 0 ||
        dsa_attempts == 0 || dsa_attempts > 821 || dsa_accepted != 1 ||
        dsa_hint_rows != k) abort();
    rho_count = dsa_attempts = dsa_accepted = dsa_hint_rows = 0;
}

void ct_expect_slh_randomizer(const void *p, size_t n) {
    ct_check_releases(0, 0, 0, 0);
    if (slh_randomizer != NULL || (n != 16 && n != 24 && n != 32)) abort();
    slh_randomizer = p;
    slh_width = n;
}

void ct_check_slh_sign(void) {
    if (slh_randomizer == NULL || slh_count != 1) abort();
    slh_randomizer = NULL;
    slh_width = slh_count = 0;
    ct_check_releases(0, 0, 0, 0);
}

/* The writer later supplies the actual address of R in the emitted trailer. */
void ct_expect_v3_slh_randomizer(size_t n, size_t ml_rows) {
    ct_check_releases(0, 0, 0, 0);
    if (slh_randomizer != NULL || v3_slh || (n != 16 && n != 24 && n != 32)) abort();
    if (ml_rows != 0 && ml_rows != 8) abort();
    v3_slh = 1;
    slh_width = n;
    v3_ml_rows = ml_rows;
}

void ct_check_v3_slh_sign(const void *p) {
    if (!v3_slh || slh_randomizer != p || slh_count != 1) abort();
    if (v3_ml_rows != 0) ct_check_dsa_sign(v3_ml_rows);
    v3_slh = 0;
    v3_ml_rows = 0;
    ct_check_slh_sign();
}
