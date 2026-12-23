# `LEMMAS_VERIFIED_HODGE.md` — ملحق المزامنة والتحديث حتى `CI #45` (الموجة 48)

**التصريح الصريح:** لم أثبت المسألة (حدسية هودج العامة لا تزال مفتوحة).
**مرجع CI الفعلي على GitHub:** `Musab-Banat/hodge-lean4` — الفرع `main@60f763a68c` — التشغيل **`CI #45`** (`https://github.com/Musab-Banat/hodge-lean4/actions/runs/51257204639`، `completed/success`، `2026-12-23T05:32:50Z`، **`23/23`** وحدة مستوردة في `Hodge.lean` ومصرَّفة على `Lean 4.36.0`).

## إضافات مُتحقَّق منها في `CI #44` و`CI #45` (لم تكن مذكورة في نسخة `CI #36`)

| الوحدة | الموجة | الحالة | الملاحظات |
| --- | :---: | :---: | --- |
| `Hodge/KumGammaNIsotypicWave30.lean` | الموجة 30 | **`CI-VERIFIED` (`CI #44` / `CI #45`)** | تفكيك `Γ_n`-isotypic لتصحيحات `Kum_n`؛ ترويسة `UNCOMPILED` قديمة تحتاج تحديثاً عبر `update_uncompiled_headers.py` |
| `Hodge/SoldatenkovR22Wave32.lean` | الموجة 32 | **`CI-VERIFIED` (`CI #44` / `CI #45`)** | حسابات الرتبة `22` / Soldatenkov؛ ترويسة `UNCOMPILED` قديمة تحتاج تحديثاً عبر `update_uncompiled_headers.py` |

## ترقيات التدقيق النقدي (معلَّقة بانتظار `CI #46` — `UNCOMPILED`)

- `verify_hodge_lean.sh`: إضافة `bv_decide|unsafe|partial|implemented_by` إلى `FORBIDDEN_RE`، فحص توازن التعليقات المتداخلة، فرض مطابقة `1:1` بين `theorem`/`lemma` و`#print axioms`، وإدراج `Hodge.lean` الجذري افتراضياً.
- `Hodge/WeilMumfordObstruction.lean`: إضافة `kunneth_matches_weyl_integral`، `mumford_weyl_gap_eq_2`، `mumford_weyl_exceeds_divisors`، `mumford_h4_matches_h2_weyl`، و`weil_vs_mumford_nondivisor_gap` (`17/17` `#print axioms`).
- **5 وحدات موجات 39–46 معلَّقة (`UNCOMPILED` حتى `CI #46`):** `FujikiMukaiWave39.lean`، `OG10BranchingD13Wave40.lean`، `OG6BranchingD5Wave41.lean`، `K3Hilb34BranchingWave42.lean`، `Kum23B4LLVWave46.lean` (`40/40` `#print axioms`، اجتازت البوابة الساكنة Layer-1).

## ملاحظة ترويسات `UNCOMPILED` القديمة (`17/23` ملفاً في `main@60f763a68c`)

الملفات الـ `17` التالية نجحت بالفعل في `CI #45` لكن ترويستها ما زالت تحوي `UNCOMPILED`:
`K3Hilb4BettiLLV`, `K3Hilb5BettiLLV`, `K3Hilb6BettiLLV`, `K3Hilb6LLVWave11`, `K3Hilb7LLVWave18`, `Kum23BettiLLV`, `Kum4BettiLLV`, `Kum5BettiLLV`, `Kum6BettiLLV`, `Kum7LLVWave17`, `Kum8LLVWave21`, `KumGammaNIsotypicWave30`, `KummerB4LLVWave16`, `OG10BettiLLV`, `OG10HodgeDiamond`, `OG6D5LLV`, `SoldatenkovR22Wave32`.
