/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/LocallyPrincipalAffineComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.EffectiveCartierComplement
import Preliminaries.Tags.StacksAttribute

/-!
# The complement of a locally principal closed subscheme

The inclusion of the complement of a locally principal closed subscheme of a scheme `X` is an affine
morphism. It suffices that locally on affine opens the closed subset is the zero locus of one
function `a`: the complement is then the basic open of `a`.

## Main results

* `DCAG.Divisors.inf_eq_basicOpen_of_support_inter_eq`
* `DCAG.Divisors.isAffineHom_compl_of_isLocallyPrincipal`
* `DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor`

## References

* [Stacks Project, Tag 07ZT](https://stacks.math.columbia.edu/tag/07ZT)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- If the support of `I` on an affine open `V` is the zero locus of `a`, then the complement of the
support meets `V` in the basic open of `a`. -/
theorem inf_eq_basicOpen_of_support_inter_eq {V : X.affineOpens} {a : Γ(X, V.1)}
    (ha : (I.support : Set X) ∩ (V.1 : Set X) = X.zeroLocus {a} ∩ (V.1 : Set X))
    {W : X.Opens} (hW : (W : Set X) = (I.support : Set X)ᶜ) :
    W ⊓ V.1 = X.basicOpen a := by
  have h1 : (I.support : Set X) ∩ (V.1 : Set X) =
      ((X.basicOpen a : Set X)ᶜ) ∩ (V.1 : Set X) := by
    rw [ha, Scheme.zeroLocus_singleton]
  have hle : (X.basicOpen a : Set X) ⊆ (V.1 : Set X) := X.basicOpen_le a
  refine Opens.ext (Set.ext fun x ↦ ?_)
  simp only [Opens.coe_inf, Set.mem_inter_iff, hW, Set.mem_compl_iff]
  constructor
  · rintro ⟨hx, hxV⟩
    by_contra hxa
    exact hx (h1.ge ⟨hxa, hxV⟩).1
  · intro hxa
    exact ⟨fun hx ↦ (h1.le ⟨hx, hle hxa⟩).1 hxa, hle hxa⟩

/-- If the support of `I` is locally on affine opens the zero locus of one function, then the
inclusion of its complement is affine. -/
@[stacks 07ZT "the complement is affine over the base already when the support is locally a
zero locus of one section"]
theorem isAffineHom_ι_of_forall_support_inter_eq
    (hI : ∀ x : X, ∃ (V : X.affineOpens) (_ : x ∈ (V.1 : Set X)) (a : Γ(X, V.1)),
      (I.support : Set X) ∩ (V.1 : Set X) = X.zeroLocus {a} ∩ (V.1 : Set X))
    {W : X.Opens} (hW : (W : Set X) = (I.support : Set X)ᶜ) :
    IsAffineHom (Scheme.Opens.ι W) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨V, hxV, a, ha⟩ := hI x
  refine ⟨V.1, hxV, V.2, ?_⟩
  have hA : IsAffineOpen (W ⊓ V.1) :=
    inf_eq_basicOpen_of_support_inter_eq I ha hW ▸ V.2.basicOpen a
  have heq : Scheme.Opens.ι W ⁻¹ᵁ (W ⊓ V.1) = Scheme.Opens.ι W ⁻¹ᵁ V.1 := by
    rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
  exact heq ▸ hA.preimage_of_isOpenImmersion W.ι (by simp)

/-- The inclusion of the complement `W` of a locally principal closed subscheme is affine. -/
theorem isAffineHom_ι_of_isLocallyPrincipal (hI : IsLocallyPrincipal I) {W : X.Opens}
    (hW : (W : Set X) = (I.support : Set X)ᶜ) : IsAffineHom (Scheme.Opens.ι W) :=
  isAffineHom_ι_of_forall_support_inter_eq I
    (fun x ↦ by
      obtain ⟨V, hxV, a, ha⟩ := hI x
      exact ⟨V, hxV, a, by rw [I.coe_support_inter V, ha, Scheme.zeroLocus_span]⟩) hW

/-- The inclusion of the complement of a locally principal closed subscheme is affine. -/
@[stacks 07ZT]
theorem isAffineHom_compl_of_isLocallyPrincipal (hI : IsLocallyPrincipal I) :
    IsAffineHom (Scheme.Opens.ι I.support.compl) :=
  isAffineHom_ι_of_isLocallyPrincipal I hI rfl

/-- The inclusion of the complement of an effective Cartier divisor is affine. -/
@[stacks 07ZU "affineness"]
theorem isAffineHom_compl_of_isEffectiveCartierDivisor (hI : IsEffectiveCartierDivisor I) :
    IsAffineHom (Scheme.Opens.ι I.support.compl) :=
  isAffineHom_compl_of_isLocallyPrincipal I
    (isLocallyPrincipal_of_isEffectiveCartierDivisor I hI)

end DCAG.Divisors

end
