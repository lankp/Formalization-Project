/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcAffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings. It was changed by Pat Lank in
2026.
-/
module

public import Preliminaries.SetTheory.Affine
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Spectra in a big fppf site

## Main results

* `AlgebraicGeometry.exists_bigFppfOver_Spec_of_injective_appTop`: let `a` and `v` be affine objects
  of a big fppf site over `S`. The spectrum of a `Γ(a)`-algebra that embeds into `Γ(v)` is
  isomorphic to an object of the site over `a`.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `a` and `v` be affine objects of a big fppf site over `S`, let `k : Γ(a) ⟶ C` be a ring
homomorphism and `p : C ⟶ Γ(v)` an injective one. Then `Spec k` is isomorphic to a morphism `b ⟶ a`
of the site. -/
theorem exists_bigFppfOver_Spec_of_injective_appTop
    {a v : BigFppfOver B S hS}
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hv : IsAffine ((BigFppfOver.toScheme B S hS).obj v))
    {C : CommRingCat.{u}} (k : Γ((BigFppfOver.toScheme B S hS).obj a, ⊤) ⟶ C)
    {p : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)} (hp : Function.Injective p.hom) :
    ∃ (b : BigFppfOver B S hS) (i : b ⟶ a)
      (ε : (BigFppfOver.toScheme B S hS).obj b ≅ Spec C),
      ε.hom ≫ Spec.map k ≫ ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv =
        (BigFppfOver.toScheme B S hS).map i := by
  have _ := ha
  have _ := hv
  have hmk : Cardinal.mk C ≤ ((BigFppfOver.toScheme B S hS).obj v).size ^ ℵ₀ := by
    refine le_trans (le_trans (Cardinal.mk_le_of_injective hp) (le_max_right ℵ₀ _)) ?_
    rw [← Scheme.size_of_isAffine ((BigFppfOver.toScheme B S hS).obj v)]
    exact self_le_power _ one_le_aleph0
  have hsize : (Spec C).size < B.cutoff :=
    Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit C v.left.2 hmk
  exact ⟨Over.mk (Y := (⟨Spec C, hsize⟩ : B.Schemes))
      (ObjectProperty.homMk ((Spec.map k ≫
        ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv) ≫ a.hom.hom)),
    Over.homMk
      (ObjectProperty.homMk
        (Spec.map k ≫ ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv))
      (by apply ObjectProperty.hom_ext; rfl),
    Iso.refl _, Category.id_comp _⟩

end AlgebraicGeometry

end
