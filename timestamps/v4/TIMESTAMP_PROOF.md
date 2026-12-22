# Cryptographic Timestamp Proof — paper_strong-zilber-pink-geometric-variations-hodge-structure (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-zilber-pink-geometric-variations-hodge-structure (v4)`
- **Proof Package Generated:** `2026-12-22 21:34:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `80302b3e0b8878bff1a8c30dcc60d7137e52bdd937525376927eac0cfc62adbc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 21:34:37 UTC** (signed by DigiCert, serial `0x0C04B6675799A0C53B629A6FA0A878B5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 21:34 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf` | 429,123 | `149f65662e2e3c067a6d2d2310174e608e5b97436eb5d8ff244e0feffaacc697` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v4.tex` | 56,914 | `82335477be370d14f72aa7baf76d17d5d5449c70df2aa9c03b226c1cc9e6360d` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v4_source.zip` | 20,260 | `e025231e4ee1e6d5d97adce150d263e2e1a968d28bb134d35f5da65ae583cb5d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `80302b3e0b8878bff1a8c30dcc60d7137e52bdd937525376927eac0cfc62adbc`) at **`2026-12-22 21:34:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf.tsr` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf` (SHA-256 `149f65662e2e3c067a6d2d2310174e608e5b97436eb5d8ff244e0feffaacc697`) at **`2026-12-22 21:34:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `80302b3e0b8878bff1a8c30dcc60d7137e52bdd937525376927eac0cfc62adbc`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf.ots` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf` (SHA-256 `149f65662e2e3c067a6d2d2310174e608e5b97436eb5d8ff244e0feffaacc697`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25544512
- **GitHub:** https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25544512`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-zilber-pink-geometric-variations-hodge-structure (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf` and `strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
