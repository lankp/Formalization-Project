/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedStalkHom
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGlobalCocycle
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperCohomology

/-!
# Passing to the stalk on morphisms between shifts of the skyscraper sheaf at a closed point

Let $X$ be a locally Noetherian scheme, $x$ a closed point and $S :=
R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  When the edge morphism
$\operatorname{Hom}(S, S[n]) \to \Gamma(X, \mathcal{E}xt^n(S, S))$ of the local-to-global spectral
sequence is an isomorphism, passing to the stalk at $x$ is bijective on $\operatorname{Hom}(S,
S[n])$.  It is composed of the restriction of morphisms to an affine open neighborhood $U =
\operatorname{Spec}(R)$ of $x$ and of the localization from $R$ to $\mathcal{O}_{X,x}$.

## Main results

* `sectionsToChart_derivedSheafExt_skyscraperObj_bijective` (namespace
  `DCAG.CompleteIntersection`): the sections of $\mathcal{E}xt^q(S, S)$ over $X$ and $U$
  agree.
* `DCAG.CompleteIntersection.map_bijective_derivedStalk_restrict_skyscraperObj`: the
  localization is bijective on $\operatorname{Hom}(S|_U, S[n]|_U)$.
* `DCAG.CompleteIntersection.map_bijective_derivedStalk_skyscraperObj`: the stalk is
  bijective on $\operatorname{Hom}(S, S[n])$.

## References

* [Lan26l], Lemma 3.1
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion and $y \in U$ a point with
$x = j(y)$ closed in $X$; write $S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  The
restriction $\Gamma(X, \mathcal{E}xt^q(S, S)) \to \Gamma(U, \mathcal{E}xt^q(S, S))$ is bijective:
the sheaf is the direct image of its pullback along $i_x$, which factors through $U$. -/
theorem sectionsToChart_derivedSheafExt_skyscraperObj_bijective (R : CommRingCat.{u})
    (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R) (hy : IsClosed ({j y} : Set X)) (q : ℤ) :
    Function.Bijective (sectionsToChart j (DCAG.SheafOfModules.derivedSheafExt X.sheaf
      (skyscraperObj X (j y)) (skyscraperObj X (j y)) q)) := by
  let N := DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X (j y))
    (skyscraperObj X (j y)) q
  let i := X.fromSpecResidueField (j y)
  let M := (Scheme.Modules.pullback i).obj N
  let e : N ≅ (Scheme.Modules.pushforward i).obj M :=
    derivedSheafExtSkyscraperObjIsoPushforwardPullback (j y) hy q
  have hpre : i ⁻¹ᵁ (j ''ᵁ ⊤) = i ⁻¹ᵁ ⊤ := by
    ext p
    simp [i, Scheme.fromSpecResidueField_apply]
  have hM : Function.Bijective (sectionsToChart j ((Scheme.Modules.pushforward i).obj M)) := by
    have h : IsIso (M.presheaf.map (homOfLE hpre.le).op) := by
      rw [show homOfLE hpre.le = eqToHom hpre from Subsingleton.elim _ _]
      infer_instance
    refine (funext (sectionsToChart_apply j ((Scheme.Modules.pushforward i).obj M)) :
      ⇑(sectionsToChart j ((Scheme.Modules.pushforward i).obj M)) = _) ▸ ?_
    exact (ConcreteCategory.isIso_iff_bijective (M.presheaf.map (homOfLE hpre.le).op)).1 h
  have h1 : Function.Bijective (e.hom.val.app (op ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      ((_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso e).isIso_hom
  have h2 : Function.Bijective ((sectionsChart j).map e.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((sectionsChart j).mapIso e).isIso_hom
  have h3 : (sectionsChart j).map e.hom ∘ sectionsToChart j N =
      sectionsToChart j ((Scheme.Modules.pushforward i).obj M) ∘ e.hom.val.app (op ⊤) :=
    funext fun s ↦ (sectionsToChart_naturality j e.hom s).symm
  exact (Function.Bijective.of_comp_iff' h2 _).1 (h3 ▸ hM.comp h1)

omit [IsLocallyNoetherian X] in
/-- Let $U = \operatorname{Spec}(R)$ be an open subset of $X$ and $y \in U$ a point which is closed
in $X$, and write $S$ for the skyscraper sheaf at $y$.  Passing to the stalk at $y$ is bijective on
$\operatorname{Hom}(S|_U, S[n]|_U)$: with $\mathfrak{m} \subset R$ the ideal of $y$, $S|_U \cong
\widetilde{R/\mathfrak{m}}$, and passing to the stalk is the localization from $R$ to
$R_{\mathfrak{m}}$. -/
theorem map_bijective_derivedStalk_restrict_skyscraperObj (R : CommRingCat.{u})
    (j : Spec R ⟶ X) [IsOpenImmersion j] (y : Spec R) (hy : IsClosed ({j y} : Set X)) (n : ℤ) :
    Function.Bijective ((modulesStalkFunctor (Spec R) y).mapDerivedCategory.map :
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj (skyscraperObj X (j y)) ⟶
        (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
          ((skyscraperObj X (j y))⟦n⟧)) → _) := by
  have hmax : y.asIdeal.IsMaximal := by
    have h := hy.preimage j.continuous
    rw [← Set.image_singleton, Set.preimage_image_eq _ j.injective] at h
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 h
  let e := tildeIsoRestrictSkyscraperObj R j y hy
  exact (Functor.map_bijective_congr (Iso.refl _) e
    (((tilde.functor R).mapDerivedCategory.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso e ≪≫
        (((Scheme.Modules.restrictFunctor j).mapDerivedCategory.commShiftIso n).app _).symm)).1
    (Scheme.map_bijective_derivedStalk_tilde R y hmax _ n)

/-- **Passing to the stalk is bijective.**  Let $x$ be a closed point of a locally
Noetherian scheme $X$, $S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ and $n$ an
integer for which the edge morphism $\operatorname{Hom}(S, S[n]) \to \Gamma(X,
\mathcal{E}xt^n(S, S))$ is an isomorphism.  The map
$\operatorname{Hom}(S, S[n]) \to \operatorname{Hom}_{D(\mathcal{O}_{X,x})}(S_x, S[n]_x)$ is
bijective. -/
theorem map_bijective_derivedStalk_skyscraperObj (x : X) (hx : IsClosed ({x} : Set X)) (n : ℤ)
    (hedge : IsIso (localToGlobalEdge (skyscraperObj X x) (skyscraperObj X x) n)) :
    Function.Bijective ((modulesStalkFunctor X x).mapDerivedCategory.map :
      (skyscraperObj X x ⟶ (skyscraperObj X x)⟦n⟧) → _) := by
  obtain ⟨R, j, _, y, rfl⟩ := X.exists_Spec_apply_eq x
  rw [Scheme.map_bijective_derivedStalk_iff_restrict j y]
  have hS := derivedCategoryBBounded_isCoherent_skyscraperObj (j y) hx
  exact (map_bijective_derivedStalk_restrict_skyscraperObj R j y hx n).comp
    (map_bijective_restrictFunctor_of_isIso_localToGlobalEdge _ _ n j hS hS hedge
      (sectionsToChart_derivedSheafExt_skyscraperObj_bijective R j y hx n))

end DCAG.CompleteIntersection
