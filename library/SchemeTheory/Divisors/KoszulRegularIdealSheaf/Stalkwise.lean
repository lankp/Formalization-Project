/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/KoszulRegularIdealSheaf/Stalkwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion

/-!
# Koszul-regular ideal sheaves on affine opens

## Main results

* `RegularIdealSheaf.isKoszulRegularIdealSheaf_iff_affine`: an ideal sheaf is Koszul-regular if and
  only if, on an affine open around each point of the support of the quotient, a Koszul-regular
  sequence of the ring of sections generates it.

## References

* [Stacks Project, Definition 31.20.1 (Tag 063D)](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Lemma 31.20.4 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Definition 31.21.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry

namespace KoszulRegularIdealSheaf

/-- Over an affine open, positive-degree Koszul exactness of the germs is Koszul-regularity in the
ring of sections. -/
private theorem isKoszulSequenceExactOn_iff_isKoszulRegular (X : Scheme.{u}) {U : X.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (f : Fin r → Γ(X, U)) :
    RegularIdealSheaf.IsKoszulSequenceExactOn X.toRingedSpace U f (0 < ·) ↔
      Koszul.IsKoszulRegular f :=
  (RegularIdealSheaf.isKoszulSequenceExactOn_iff_forall_germ_isKoszulRegular
    X.toRingedSpace U f).trans (forall_isKoszulRegular_germFamily_iff X hU f)

end KoszulRegularIdealSheaf

namespace RegularIdealSheaf

/-- A sheaf of ideals on a scheme is Koszul-regular if and only if, around each point of the support
of its quotient, it is generated on an affine open by a sequence which is Koszul-regular in the ring
of sections of that open. -/
@[stacks 063G "koszul_regular"]
theorem isKoszulRegularIdealSheaf_iff_affine (X : Scheme.{u})
    (J : (structureSheafModule X.toRingedSpace).Submodule) :
    IsKoszulRegularIdealSheaf X.toRingedSpace J ↔
      ∀ x : X, x ∈ idealQuotientSupport X.toRingedSpace J →
        ∃ (U : X.affineOpens) (_hx : x ∈ (U : Set X)) (r : ℕ) (f : Fin r → Γ(X, U.1)),
          IsGeneratedByOn X.toRingedSpace J U.1 f ∧ Koszul.IsKoszulRegular f := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨U₀, hxU₀, r, f, hreg, hgen⟩ := h x hx
    obtain ⟨V, hV, hxV, hVU₀⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU₀
    refine ⟨⟨V, hV⟩, hxV, r, fun i ↦ X.presheaf.map (homOfLE hVU₀).op (f i),
      RegularIdealSheaf.isGeneratedByOn_of_le U₀ f hgen V hVU₀, ?_⟩
    exact (KoszulRegularIdealSheaf.isKoszulSequenceExactOn_iff_isKoszulRegular X hV _).mp
      (hreg.of_le V hVU₀)
  · obtain ⟨U, hxU, r, f, hgen, hf⟩ := h x hx
    exact ⟨U.1, hxU, r, f,
      (KoszulRegularIdealSheaf.isKoszulSequenceExactOn_iff_isKoszulRegular X U.2 f).mpr hf,
      hgen⟩

end RegularIdealSheaf

end DCAG.AlgebraicGeometry

end
