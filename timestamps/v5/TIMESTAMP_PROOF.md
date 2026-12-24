# Cryptographic Timestamp Proof — paper_strong-zilber-pink-geometric-variations-hodge-structure (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-zilber-pink-geometric-variations-hodge-structure (v5)`
- **Proof Package Generated:** `2026-12-24 16:41:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `31a413cbbd34f4fe24825b7675152b3fe5b61be32a2d6dccb4df97f3d5f5009a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 16:41:22 UTC** (signed by DigiCert, serial `0xB2BF02BF0066115AAFDBD6C2F0426426`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 16:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf` | 490,722 | `7fc00d8cda2b94d4f8c10b70aa73e1ad0a1295f5cb124973c40418bdc204025e` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v5.tex` | 84,447 | `15948a0dbaf3f6306fbaebf18f6776080701cd813c13955eb4211aef6edb2ae2` |
| `strong_zilber_pink_geometric_variations_hodge_structure_v5_source.zip` | 27,928 | `97b9cf066b7975c940f3d3d2c45190ae9bdf0c02a3eb85d66aa2dc2552de75ed` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `31a413cbbd34f4fe24825b7675152b3fe5b61be32a2d6dccb4df97f3d5f5009a`) at **`2026-12-24 16:41:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf.tsr` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf` (SHA-256 `7fc00d8cda2b94d4f8c10b70aa73e1ad0a1295f5cb124973c40418bdc204025e`) at **`2026-12-24 16:41:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `31a413cbbd34f4fe24825b7675152b3fe5b61be32a2d6dccb4df97f3d5f5009a`) — **Pending Bitcoin confirmation — submitted 2026-12-24 16:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf.ots` certifies `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf` (SHA-256 `7fc00d8cda2b94d4f8c10b70aa73e1ad0a1295f5cb124973c40418bdc204025e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 16:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25607377
- **GitHub:** https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v5
- **Wayback Machine** (`https://zenodo.org/records/25607377`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf` and `strong_zilber_pink_geometric_variations_hodge_structure_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
