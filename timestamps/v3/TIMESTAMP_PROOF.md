# Cryptographic Timestamp Proof — paper_mezard-parisi-regular-graphs (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mezard-parisi-regular-graphs (v3)`
- **Proof Package Generated:** `2026-12-23 03:25:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2143da66f9a9450d7f8170b28d36bdbdd8edd8e285731c0cf16ae5968f9da514`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:25:18 UTC** (signed by DigiCert, serial `0x180403539F4A10F558B820458E958B86`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `regular_mezard_parisi_v3_frozen.pdf` | 794,206 | `d75f2ce092766f3fe9fb3d4618f767becc3a55d7dc1a128d70cd050e1f840be9` |
| `regular_mezard_parisi_v3.tex` | 128,487 | `a9983583a132f986f0df52bcb9b4103482cd07c209f8b396f6f92f4bf5b4ab13` |
| `regular_mezard_parisi_v3_source.zip` | 148,637 | `5f40a85487ea95d94105777566ab3fb8c5d9b06a4705595b10eac97b8c091c35` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2143da66f9a9450d7f8170b28d36bdbdd8edd8e285731c0cf16ae5968f9da514`) at **`2026-12-23 03:25:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `regular_mezard_parisi_v3_frozen.pdf.tsr` certifies `regular_mezard_parisi_v3_frozen.pdf` (SHA-256 `d75f2ce092766f3fe9fb3d4618f767becc3a55d7dc1a128d70cd050e1f840be9`) at **`2026-12-23 03:25:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2143da66f9a9450d7f8170b28d36bdbdd8edd8e285731c0cf16ae5968f9da514`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `regular_mezard_parisi_v3_frozen.pdf.ots` certifies `regular_mezard_parisi_v3_frozen.pdf` (SHA-256 `d75f2ce092766f3fe9fb3d4618f767becc3a55d7dc1a128d70cd050e1f840be9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550608
- **GitHub:** https://github.com/david44hello/paper_mezard-parisi-regular-graphs/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550608`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mezard-parisi-regular-graphs/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mezard-parisi-regular-graphs`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mezard-parisi-regular-graphs (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `regular_mezard_parisi_v3_frozen.pdf` and `regular_mezard_parisi_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
