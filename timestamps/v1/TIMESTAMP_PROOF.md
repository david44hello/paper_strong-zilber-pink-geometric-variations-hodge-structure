# Cryptographic Timestamp Proof — paper_strong-zilber-pink-geometric-variations-hodge-structure (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-zilber-pink-geometric-variations-hodge-structure (v1)`
- **Proof Package Generated:** `2026-12-20 04:14:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `07ff15e693b5557c30973ecd368091801d9a442753b3c1e34519a194b491921f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 04:14:10 UTC** (signed by DigiCert, serial `0xAEE10081CFD7371CB4ACE2ECD0DFB2E6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 04:14 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 425 | `003222e43e08ce0e6a90336586dda1a64fc5220e6cbaef56c6e601244be9a22e` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf` | 394,828 | `5f5d0ce27f6b8c1a53a38725c265d8cf88b259a2e1cfecf06053cfd75b2a7dec` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `07ff15e693b5557c30973ecd368091801d9a442753b3c1e34519a194b491921f`) at **`2026-12-20 04:14:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf.tsr` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf` (SHA-256 `5f5d0ce27f6b8c1a53a38725c265d8cf88b259a2e1cfecf06053cfd75b2a7dec`) at **`2026-12-20 04:14:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `07ff15e693b5557c30973ecd368091801d9a442753b3c1e34519a194b491921f`) — **Pending Bitcoin confirmation — submitted 2026-12-20 04:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf.ots` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf` (SHA-256 `5f5d0ce27f6b8c1a53a38725c265d8cf88b259a2e1cfecf06053cfd75b2a7dec`) — **Pending Bitcoin confirmation — submitted 2026-12-20 04:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf` and `strong_zilber_pink_geometric_variations_hodge_structure_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
