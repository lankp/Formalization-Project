/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.SetTheory.ENat.WithBotNatCast
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.TwistedSheaf.Descent

/-!
# The dimension of the support of a coherent sheaf on a proper scheme

A quasi-compact scheme locally of finite type over a field has finite dimension. In particular the
support of a sheaf of modules on a proper scheme over a field has finite dimension, which is a
natural number if the support is not empty.

## Main definitions

* `AlgebraicGeometry.natDimSupp`: the dimension of the support of a sheaf of modules, as a natural
  number.

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_le_of_isAffineOpen`: the Krull dimension of the local ring
  at a point of an affine open `U` is at most that of `Γ(X, U)`.
* `AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType`: a quasi-compact scheme
  locally of finite type over a field has finite dimension.
* `AlgebraicGeometry.topologicalKrullDim_supp_ne_top`: on a proper scheme over a field, supports
  have finite dimension.
* `AlgebraicGeometry.coe_natDimSupp_eq`: on a proper scheme over a field, `natDimSupp ℱ` is the
  dimension of the support of `ℱ` if the support is not empty.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An element of `WithBot ℕ∞` other than `⊥` and `⊤` is the natural number it defines. -/
private theorem coe_unbotD_toNat_eq {x : WithBot ℕ∞} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ((x.unbotD 0).toNat : WithBot ℕ∞) = x := by
  induction x with
  | bot => exact absurd rfl hb
  | coe y =>
    induction y with
    | top => exact absurd rfl ht
    | coe m => simp

/-- An element of `WithBot ℕ∞` other than `⊤` is at most some natural number. -/
theorem exists_natCast_le_of_ne_top {x : WithBot ℕ∞} (hx : x ≠ ⊤) :
    ∃ n : ℕ, x ≤ (n : WithBot ℕ∞) := by
  by_cases hb : x = ⊥
  · exact ⟨0, hb ▸ bot_le⟩
  · exact ⟨_, (coe_unbotD_toNat_eq hb hx).ge⟩

/-- The Krull dimension of the local ring at a point of an affine open `U` is at most that of the
ring of sections over `U`. -/
theorem ringKrullDim_stalk_le_of_isAffineOpen {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    ringKrullDim (X.presheaf.stalk (x : X)) ≤ ringKrullDim Γ(X, U) := by
  have := hU.isLocalization_stalk x
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf x).asIdeal
    (X.presheaf.stalk (x : X))]
  exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

/-- The ring of sections over an affine open of a scheme locally of finite type over a field has
finite Krull dimension. -/
theorem ringKrullDim_ne_top_of_locallyOfFiniteType (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (V : X.affineOpens) :
    ringKrullDim Γ(X, (V : X.Opens)) ≠ ⊤ := by
  let : Field Γ(Spec (.of k), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)).toField
  let : Algebra (Γ(Spec (.of k), ⊤)) (Γ(X, (V : X.Opens))) :=
    (f.appLE ⊤ (V : X.Opens) (by simp)).hom.toAlgebra
  have : Algebra.FiniteType (Γ(Spec (.of k), ⊤)) (Γ(X, (V : X.Opens))) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE (isAffineOpen_top _) V.2 (by simp))
  exact ringKrullDim_ne_top_of_finiteType (κ := Γ(Spec (.of k), ⊤))

/-- A quasi-compact scheme locally of finite type over a field has finite dimension. -/
theorem topologicalKrullDim_ne_top_of_locallyOfFiniteType (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X] :
    topologicalKrullDim X ≠ ⊤ := by
  classical
  obtain ⟨s, hs, hcov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  choose n hn using fun V : X.affineOpens ↦
    exists_natCast_le_of_ne_top (ringKrullDim_ne_top_of_locallyOfFiniteType k f V)
  refine ne_top_of_le_ne_top (b := ((hs.toFinset.sup n : ℕ) : WithBot ℕ∞))
    (natCast_ne_top_withBot _) ?_
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk X]
  refine iSup_le fun x ↦ ?_
  have hx : x ∈ (⊤ : X.Opens) := trivial
  simp only [hcov, Opens.mem_iSup] at hx
  obtain ⟨V, hV, hxV⟩ := hx
  calc ringKrullDim (X.presheaf.stalk x)
      ≤ ringKrullDim Γ(X, (V : X.Opens)) := ringKrullDim_stalk_le_of_isAffineOpen V.2 ⟨x, hxV⟩
    _ ≤ (n V : WithBot ℕ∞) := hn V
    _ ≤ ((hs.toFinset.sup n : ℕ) : WithBot ℕ∞) :=
        Nat.cast_le.2 (Finset.le_sup (f := n) (hs.mem_toFinset.mpr hV))

/-- A proper scheme over a field has finite dimension. -/
theorem topologicalKrullDim_ne_top_of_isProper (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] : topologicalKrullDim X ≠ ⊤ :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  topologicalKrullDim_ne_top_of_locallyOfFiniteType k f

/-- The support of a sheaf of modules on a proper scheme over a field has finite dimension. -/
theorem topologicalKrullDim_supp_ne_top (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules) :
    topologicalKrullDim (SheafOfModules.supp F) ≠ ⊤ :=
  ne_top_of_le_ne_top (topologicalKrullDim_ne_top_of_isProper k f)
    (topologicalKrullDim_subspace_le X (SheafOfModules.supp F))

/-- The dimension of the support of a sheaf of modules, as a natural number; it is `0` if the
support is empty or of infinite dimension. -/
noncomputable def natDimSupp {X : Scheme.{u}} (F : X.Modules) : ℕ :=
  ((topologicalKrullDim (SheafOfModules.supp F)).unbotD 0).toNat

/-- On a proper scheme over a field, `natDimSupp ℱ` is the dimension of the support of `ℱ` if the
support is not empty. -/
theorem coe_natDimSupp_eq (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (F : X.Modules) (hF : SheafOfModules.supp F ≠ ∅) :
    (natDimSupp F : WithBot ℕ∞) = topologicalKrullDim (SheafOfModules.supp F) :=
  coe_unbotD_toNat_eq (fun h ↦ hF ((topologicalKrullDim_supp_eq_bot_iff F).1 h))
    (topologicalKrullDim_supp_ne_top k f F)

end AlgebraicGeometry

end
