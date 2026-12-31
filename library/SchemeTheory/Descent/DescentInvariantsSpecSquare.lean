/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentInvariantsSpecSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumCocycleDiagram
public import SchemeTheory.Descent.DescentDatumStepThreeToFive

/-!
# The spectrum of the invariants of a descent datum

Let $D$ be a descent datum relative to a surjective flat morphism $X \to S$ of affine schemes, with
scheme $V$ over $X$, and let $E \subseteq V$ be an invariant intersection of a nonempty family of
quasi-compact opens. Then the ring of functions on $E$ is the base change to
$\Gamma(X, \mathcal{O}_X)$ of its subalgebra of invariants. In terms of schemes, such a base change
of algebras is a fibre product over $S$.

## Main results

* `AlgebraicGeometry.isPullback_specMap_algebraMap_of_isPushout`: the spectrum of a pushout of
  algebras is a fibre product over `S`.
* `AlgebraicGeometry.DescentDatum.isPushout_descentInvariants`: the statement on invariants.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be a morphism of affine schemes and `C` the base change to `Γ(X, ⊤)` of a
`Γ(S, ⊤)`-algebra `C₀`. Then `Spec C` is the fibre product `Spec C₀ ×[S] X`. -/
theorem isPullback_specMap_algebraMap_of_isPushout {S X : Scheme.{u}} [IsAffine S] [IsAffine X]
    (f : X ⟶ S) (C₀ C : Type u) [CommRing C₀] [CommRing C]
    [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)] [Algebra ↥Γ(S, ⊤) C₀] [Algebra ↥Γ(S, ⊤) C]
    [Algebra ↥Γ(X, ⊤) C] [Algebra C₀ C]
    [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) C] [IsScalarTower ↥Γ(S, ⊤) C₀ C]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hpo : Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤) C₀ C) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) C)) ≫ X.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))
      f (Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) C₀)) ≫ S.isoSpec.inv) := by
  have h0 : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) C)))
      (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) C₀))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_iff_isPushout.mpr hpo)
  refine h0.of_iso (Iso.refl _) X.isoSpec.symm (Iso.refl _) S.isoSpec.symm
    ((Category.id_comp _).symm) (by simp) ?_ ((Category.id_comp _).symm)
  rw [Iso.symm_hom, Iso.symm_hom, hRA]
  exact Scheme.isoSpec_inv_naturality f

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (E : Set D.over.left)
    [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)] [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hRC : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    [IsAffine S] [IsAffine X] [Flat f] [Surjective f] [QuasiSeparatedSpace D.over.left]
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

include hRA hRC hAC hU hE in
/-- Let `f : X ⟶ S` be a surjective flat morphism of affine schemes, `D` a descent datum relative to
`f` whose scheme `V` is quasi-separated, and `E ⊆ V` an invariant intersection of a nonempty family
of quasi-compact opens. The ring of functions on `E` is the base change to `Γ(X, ⊤)` of its
`Γ(S, ⊤)`-subalgebra of invariants. -/
theorem isPushout_descentInvariants :
    Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤)
      (ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)
        (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
      ↥(D.over.left.sectionsRingOnSubset E) := by
  have _ : Module.FaithfullyFlat ↥Γ(S, ⊤) ↥Γ(X, ⊤) := faithfullyFlat_of_algebraMap_eq_appTop f hRA
  obtain ⟨Q₃, i₃, j₃, Λ, Λ', hQ₃, hΛ₁, hΛ₂, hΛ₁', hΛ₂', hcoc⟩ :=
    D.exists_cocycleDiagram_descentAlgebraTransition E hRA U hU hE h₁ h₂
  exact D.isPushout_descentInvariants_of_cocycle E hRA hRC hAC U hU hE h₁ h₂
    (D.unitCoassoc_descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂ hQ₃ hΛ₁ hΛ₂ hΛ₁' hΛ₂'
      hcoc)

end DescentDatum

end AlgebraicGeometry
