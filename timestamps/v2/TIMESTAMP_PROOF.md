# Cryptographic Timestamp Proof — paper_relative-lehmer-arbitrary-dimension-torsion-fields (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relative-lehmer-arbitrary-dimension-torsion-fields (v2)`
- **Proof Package Generated:** `2026-12-23 14:36:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cebde9bfedbc60b8a0cbc64c60ede00ee5ad877cfc4662220ec17ec1ca5cd6b9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:36:25 UTC** (signed by DigiCert, serial `0x17908B8E76107CBDECAF04DA1ECEF370`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf` | 588,720 | `2ee6c650dff1ebfc70ed13a3f46f4d1ffcf9ed78dc7dc315ec993c75853ffd95` |
| `relative_lehmer_arbitrary_dimension_torsion_fields_v2_source.zip` | 30,999 | `01c85c9cb3daa7a3cecc751ecc0073c62662c8e6704d08b78031b5e86587e654` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cebde9bfedbc60b8a0cbc64c60ede00ee5ad877cfc4662220ec17ec1ca5cd6b9`) at **`2026-12-23 14:36:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf.tsr` certifies `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf` (SHA-256 `2ee6c650dff1ebfc70ed13a3f46f4d1ffcf9ed78dc7dc315ec993c75853ffd95`) at **`2026-12-23 14:36:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cebde9bfedbc60b8a0cbc64c60ede00ee5ad877cfc4662220ec17ec1ca5cd6b9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf.ots` certifies `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf` (SHA-256 `2ee6c650dff1ebfc70ed13a3f46f4d1ffcf9ed78dc7dc315ec993c75853ffd95`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568702
- **GitHub:** https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568702`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_relative-lehmer-arbitrary-dimension-torsion-fields`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf` and `relative_lehmer_arbitrary_dimension_torsion_fields_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
