# Cryptographic Timestamp Proof — paper_chabauty-kim-number-fields (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_chabauty-kim-number-fields (v2)`
- **Proof Package Generated:** `2026-12-23 10:15:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dc55e8b11a9c16a3cae158dff45bd23969ead20b204254de50f574b4cbdc2306`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:15:13 UTC** (signed by DigiCert, serial `0xE038C80FCCE8AE1A38E034D487BEE6EC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `chabauty_kim_number_fields_v2_frozen.pdf` | 724,685 | `8e1c523a9fbcb832f111c50108deeac47fca56b28f5670b538e33d75c6bfa223` |
| `chabauty_kim_number_fields_v2.tex` | 116,837 | `4f7845b737d9cf985cbe7b120e6a528cb15d4317a0e1f3c5d4b8566c2200f6b1` |
| `chabauty_kim_number_fields_v2_source.zip` | 122,279 | `d2d4014cb13331fc847fb91a2311b4ebc9f6b15c5cb5c0771a8bf74062c0eac5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dc55e8b11a9c16a3cae158dff45bd23969ead20b204254de50f574b4cbdc2306`) at **`2026-12-23 10:15:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `chabauty_kim_number_fields_v2_frozen.pdf.tsr` certifies `chabauty_kim_number_fields_v2_frozen.pdf` (SHA-256 `8e1c523a9fbcb832f111c50108deeac47fca56b28f5670b538e33d75c6bfa223`) at **`2026-12-23 10:15:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dc55e8b11a9c16a3cae158dff45bd23969ead20b204254de50f574b4cbdc2306`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `chabauty_kim_number_fields_v2_frozen.pdf.ots` certifies `chabauty_kim_number_fields_v2_frozen.pdf` (SHA-256 `8e1c523a9fbcb832f111c50108deeac47fca56b28f5670b538e33d75c6bfa223`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560746
- **GitHub:** https://github.com/david44hello/paper_chabauty-kim-number-fields/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560746`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_chabauty-kim-number-fields/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_chabauty-kim-number-fields`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_chabauty-kim-number-fields (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `chabauty_kim_number_fields_v2_frozen.pdf` and `chabauty_kim_number_fields_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
