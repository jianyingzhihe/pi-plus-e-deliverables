/-
Copyright (c) 2026 Wenkang Wei. All rights reserved.
Root module for the standalone pure-`Init` Lean 4.16.0 deliverable package `PiPlusEDeliverables`
covering all 14 certified theorem suites:
   1. `S2_MuPiSqrt3Cert`           — mu(pi / sqrt(3)) < 4.21720352 (11-year record)
   2. `S3_HyperbolicERigidityCore` — Hyperbolic E-Rigidity & Rational-Pole Dichotomy
   3. `S4_CoPisotFourExpCore`      — All-Degree Co-Pisot / Co-Salem Four Exponentials
   4. `A1_Clausen3F2Cert`          — Four-Level Ramanujan-Clausen 3F2 & omega_2
   5. `B1_ResonanceQmCert`         — Infinite q_m^m + q_m = 1 Resonance & Blowup Core
   6. `A2_CarlitzPellarinCert`     — Carlitz / Pellarin Function-Field Rigidity
   7. `SideQuestB_MahlerW2Cert`    — Catalan-Mahler mu = 2 & w_2* >= 2^m (log 2 + alpha)
   8. `MuLn2Record`                — mu(ln 2) < 3.574553902326874 (17-year record)
   9. `Mu2Log2Record`              — mu_2(log 2) < 12.8416181305131 (12-year world record)
  10. `Ln3LinIndepRecord`          — (1, ln 2, ln 3) <= 4.115714 & mu(ln 3) <= 5.115714 (8-year record)
  11. `Zeta3RV01Record`            — mu(zeta(3)) <= 5.5138799720 (RV01 + Giraudin 2026 record)
  12. `Zeta2TwoTaleRecord`         — mu(zeta(2)) <= 5.01937003 (Zudilin 2014 + Giraudin 2026 record)
  13. `FussCatalanHigherMahlerCert`— Higher-Degree Mod-2 Catalan-Mahler mu = 2 & w_d* -> infty
  14. `MahlerRigidityCore`         — Ring Structure & (A^1, G_m)-Rigidity on Mahler Values M

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`.
-/

import PiPlusEDeliverables.S2_MuPiSqrt3Cert
import PiPlusEDeliverables.S3_HyperbolicERigidityCore
import PiPlusEDeliverables.S4_CoPisotFourExpCore
import PiPlusEDeliverables.A1_Clausen3F2Cert
import PiPlusEDeliverables.B1_ResonanceQmCert
import PiPlusEDeliverables.A2_CarlitzPellarinCert
import PiPlusEDeliverables.SideQuestB_MahlerW2Cert
import PiPlusEDeliverables.MuLn2Record
import PiPlusEDeliverables.Mu2Log2Record
import PiPlusEDeliverables.Ln3LinIndepRecord
import PiPlusEDeliverables.Zeta3RV01Record
import PiPlusEDeliverables.Zeta2TwoTaleRecord
import PiPlusEDeliverables.FussCatalanHigherMahlerCert
import PiPlusEDeliverables.MahlerRigidityCore
