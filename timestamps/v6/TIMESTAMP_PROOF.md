# Cryptographic Timestamp Proof — paper_strong-zilber-pink-geometric-variations-hodge-structure (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-zilber-pink-geometric-variations-hodge-structure (v6)`
- **Proof Package Generated:** `2026-12-26 23:30:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `95d5049ad461fc5df8a7e09b13f5e406f7e6b832ef7c461781a01a7bb5a411db`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:30:22 UTC** (signed by DigiCert, serial `0xAAF66D1E1F7B485E71B283FC12F40E7B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf` | 516,876 | `54df2d0b107b21a811969adab4a9860a8e792f53a8f31802115c2cdd41c1ed48` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v6.tex` | 84,839 | `fa640009b3b6135b4c89fc301a906a11b824e85c4fbb41e8728c1a240fcca4ed` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v6_source.zip` | 27,991 | `a8ff3768cdf6b2576f5e253becfe179d27a0fc5e169c609a05c3dc4d126eeeb5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `95d5049ad461fc5df8a7e09b13f5e406f7e6b832ef7c461781a01a7bb5a411db`) at **`2026-12-26 23:30:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf.tsr` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf` (SHA-256 `54df2d0b107b21a811969adab4a9860a8e792f53a8f31802115c2cdd41c1ed48`) at **`2026-12-26 23:30:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `95d5049ad461fc5df8a7e09b13f5e406f7e6b832ef7c461781a01a7bb5a411db`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf.ots` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf` (SHA-256 `54df2d0b107b21a811969adab4a9860a8e792f53a8f31802115c2cdd41c1ed48`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670441
- **GitHub:** https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670441`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v6`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-zilber-pink-geometric-variations-hodge-structure (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf` and `strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
