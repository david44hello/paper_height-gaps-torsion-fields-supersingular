# Cryptographic Timestamp Proof — paper_height-gaps-torsion-fields-supersingular (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_height-gaps-torsion-fields-supersingular (v2)`
- **Proof Package Generated:** `2026-12-23 13:51:05 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8ea5fdf405e783a1f089e93cfdce5ddbc7df6fe751a5c282d10d489cf1ba4fbc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:51:03 UTC** (signed by DigiCert, serial `0x90B6B6008DB60983419F411D11BFB9C8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981317 at 2026-12-23 15:06:02 UTC** (block hash `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `height_gaps_torsion_fields_supersingular_v2_frozen.pdf` | 579,559 | `4a37826126153428d0d2cc754edcbe336cb715abdef6978682691377266ef230` |
| `height_gaps_torsion_fields_supersingular_v2_source.zip` | 26,763 | `834e42774238f0e6506229c644d013764f0bed8eb17fa67b490506bd0d0d276b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8ea5fdf405e783a1f089e93cfdce5ddbc7df6fe751a5c282d10d489cf1ba4fbc`) at **`2026-12-23 13:51:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `height_gaps_torsion_fields_supersingular_v2_frozen.pdf.tsr` certifies `height_gaps_torsion_fields_supersingular_v2_frozen.pdf` (SHA-256 `4a37826126153428d0d2cc754edcbe336cb715abdef6978682691377266ef230`) at **`2026-12-23 13:51:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8ea5fdf405e783a1f089e93cfdce5ddbc7df6fe751a5c282d10d489cf1ba4fbc`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).
- **OpenTimestamps (`.ots`):** `height_gaps_torsion_fields_supersingular_v2_frozen.pdf.ots` certifies `height_gaps_torsion_fields_supersingular_v2_frozen.pdf` (SHA-256 `4a37826126153428d0d2cc754edcbe336cb715abdef6978682691377266ef230`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567820
- **GitHub:** https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25567820`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_height-gaps-torsion-fields-supersingular`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_height-gaps-torsion-fields-supersingular (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `height_gaps_torsion_fields_supersingular_v2_frozen.pdf` and `height_gaps_torsion_fields_supersingular_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
