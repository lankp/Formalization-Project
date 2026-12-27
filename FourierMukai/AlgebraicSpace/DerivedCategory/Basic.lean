/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs

/-!
# Characterizing lemmas for the derived category of an algebraic space

Lemmas on the definitions of `FourierMukai/AlgebraicSpace/DerivedCategory/Defs.lean`: the conditions
that define `coh X`, `D^b_coh(X)`, `D_{qc,T}(X)` and the compact generators of `D_qc(X)`, and the
value of the adjunction `Lf^* ⊣ Rf_*`.  Other files use them, and not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Categories

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-- An `𝒪_X`-module is in `coh X` if and only if it is quasi-coherent and coherent on the small
étale site. -/
theorem coh_iff {X : AlgebraicSpaces B S hS} {M : Space.Modules.{u, u} B S hS X.1 X.2} :
    coh X M ↔ SheafOfModules.IsQuasicoherentOnSite M ∧ SheafOfModules.IsCoherentOnSite M :=
  .rfl

/-- An object is in `D^b_coh(X)` if and only if it is in `D^b_qc(X)` and pseudo-coherent. -/
theorem dbCoh_iff {X : AlgebraicSpaces B S hS} {E : D B S hS X} :
    DbCoh X E ↔ Dbqc X E ∧ IsPseudoCoherent X E :=
  .rfl

/-- An object of `D^b_coh(X)` is in `D^b_qc(X)`. -/
theorem DbCoh.dbqc {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : DbCoh X E) : Dbqc X E :=
  (dbCoh_iff.1 hE).1

/-- An object of `D^b_coh(X)` is in `D_qc(X)`. -/
theorem DbCoh.dqc {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : DbCoh X E) : Dqc X E :=
  hE.dbqc.2

/-- An object of `D^b_coh(X)` is pseudo-coherent. -/
theorem DbCoh.isPseudoCoherent {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : DbCoh X E) :
    IsPseudoCoherent X E :=
  (dbCoh_iff.1 hE).2

/-- An object is in `D_{qc,T}(X)` if and only if it is in `D_qc(X)` and its cohomology sheaves are
supported on `T`. -/
theorem dqcSupported_iff {X : AlgebraicSpaces B S hS} {T : Set (points B S hS X.1)}
    {E : D B S hS X} :
    DqcSupported X T E ↔ Dqc X E ∧ Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T E :=
  .rfl

/-- `E` lies in `D^b_{coh,Z}(X)` if and only if `E ∈ D^b_coh(X)` and `E` is supported on `Z`. -/
theorem dbCohSupported_iff {X : AlgebraicSpaces B S hS} {Z : Set (Pts X)} {E : D B S hS X} :
    DbCohSupported X Z E ↔ DbCoh X E ∧ supp X E ⊆ Z :=
  Iff.rfl

/-- The support of each cohomology sheaf of `E` is contained in the support of `E`. -/
theorem supportOfSheaf_homology_subset_supp (X : AlgebraicSpaces B S hS) (E : D B S hS X) (j : ℤ) :
    supportOfSheaf B S hS X.1
      ((SheafOfModules.toSheaf
          (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) ⊆
      supp X E :=
  Set.subset_iUnion_of_subset j subset_rfl

end Categories

section Functors

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- The adjunction `Lf^* ⊣ Rf_*` is AxiomMath's `smallEtaleDerivedAdjunction`. -/
theorem pullPushAdj_eq (f : X ⟶ Y) : pullPushAdj f = smallEtaleDerivedAdjunction B S hS f :=
  rfl

end Functors

end FourierMukai.AlgebraicSpace

namespace FourierMukai

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace AlgebraicSpace

/-- `P` compactly generates `D_qc(Y)` if and only if it is compact and detects the zero objects. -/
theorem isCompactGeneratorQc_iff {Y : AlgebraicSpaces B S hS}
    {P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} :
    IsCompactGeneratorQc P ↔ IsCompactObject.{u} P ∧
      ∀ E : D B S hS Y, Dqc Y E → (∀ (n : ℤ) (g : (qcObj P)⟦n⟧ ⟶ E), g = 0) → Limits.IsZero E :=
  .rfl

/-- A compact generator of `D_qc(Y)` is a compact object. -/
theorem IsCompactGeneratorQc.isCompactObject {Y : AlgebraicSpaces B S hS}
    {P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (hP : IsCompactGeneratorQc P) :
    IsCompactObject.{u} P :=
  (isCompactGeneratorQc_iff.1 hP).1

/-- An object of `D_qc(Y)` that receives only zero maps from the shifts of a compact generator is
zero. -/
theorem IsCompactGeneratorQc.isZero {Y : AlgebraicSpaces B S hS}
    {P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Dqc Y E) (h : ∀ (n : ℤ) (g : (qcObj P)⟦n⟧ ⟶ E), g = 0) :
    Limits.IsZero E :=
  (isCompactGeneratorQc_iff.1 hP).2 E hE h

end AlgebraicSpace

end FourierMukai
