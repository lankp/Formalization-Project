/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/StandardCoveringDisjointUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.Descent.Sites.Cohomology.Cech.CoproductRefinement
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion

/-!
# The disjoint union of a standard covering

`τ` is one of the Zariski, étale, smooth, syntomic and fppf topologies.

## Main results

* `AlgebraicGeometry.IsStandardCovering.ofArrows_mem_precoverage`: a standard `τ`-covering is a
  `τ`-covering.
* `AlgebraicGeometry.isIso_cechComplexMap_coproductRefinement_over`: for a sheaf on the schemes over
  `S`, the Čech complexes of a finite covering and of the disjoint union of its members are
  isomorphic.
* `AlgebraicGeometry.Scheme.zariskiTopology_le_grothendieckTopology`: the Zariski topology is
  coarser than `τ`.

## References

* [Stacks Project, Tag 03F4](https://stacks.math.columbia.edu/tag/03F4)
* [Stacks Project, Tag 03FI](https://stacks.math.columbia.edu/tag/03FI)
* [Stacks Project, Tag 03OZ](https://stacks.math.columbia.edu/tag/03OZ)
* [Stacks Project, Tag 03X9](https://stacks.math.columbia.edu/tag/03X9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

-- The property is named by a local `P`: the class `@Etale` has not the type `MorphismProperty`.
/-- The category of étale schemes over `S` has finite coproducts. -/
instance Scheme.Etale.hasFiniteCoproducts (S : Scheme.{u}) : HasFiniteCoproducts S.Etale := by
  let P : MorphismProperty Scheme.{u} := @Etale
  change HasFiniteCoproducts (MorphismProperty.Over P ⊤ S)
  infer_instance

/-- A standard `τ`-covering is a `τ`-covering. -/
theorem IsStandardCovering.ofArrows_mem_precoverage (τ : CoveringTopology) {T : Scheme.{u}}
    [IsAffine T] {I : Type w} (U : I → Scheme.{u}) (f : ∀ i, U i ⟶ T)
    (h : IsStandardCovering τ U f) :
    Presieve.ofArrows U f ∈ Scheme.precoverage (coveringMorphismProperty τ) T := by
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa only [Set.mem_iUnion, Set.mem_range] using
      Set.eq_univ_iff_forall.mp h.jointly_surjective x
  · have hU : IsAffine (U i) := h.affine_source i
    cases τ with
    | fppf => exact ⟨(h.standard i).1, (h.standard i).2.locallyOfFinitePresentation⟩
    | syntomic =>
        intro x
        rw [syntomicAt_iff]
        refine ⟨⟨⊤, isAffineOpen_top (U i)⟩, by simp, ⟨⊤, isAffineOpen_top T⟩, by simp, ?_⟩
        let : Algebra Γ(T, ⊤) Γ(U i, ⊤) := (f i).appTop.hom.toAlgebra
        have : Algebra.IsRelativeGlobalCompleteIntersection Γ(T, ⊤) Γ(U i, ⊤) := h.standard i
        have hmap : (f i).appTop = (f i).appLE (⊤ : T.Opens) (⊤ : (U i).Opens) le_top := by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
          congr 1
        rw [← hmap]
        exact Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection _ _
    | smooth =>
        have hs : (f i).appTop.hom.IsStandardSmooth := h.standard i
        exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).2 hs.smooth
    | etale => exact h.standard i
    | zariski =>
        obtain ⟨a, e, hEq⟩ := h.standard i
        rw [hEq]
        infer_instance

/-- If `C` is finitary extensive with finite limits, then so is the category of objects over `T`. -/
instance overFinitaryExtensive {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [FinitaryExtensive C] (T : C) : FinitaryExtensive (Over T) :=
  finitaryExtensive_of_preserves_and_reflects (Over.forget T)

/-- The extensive topology is coarser than `J` if every finite coproduct is covered for `J` by its
summands. -/
private theorem extensiveTopology_le_of_ofArrows_mem {C : Type*} [Category C]
    [FinitaryPreExtensive C] (J : GrothendieckTopology C)
    (h : ∀ {T : C} {I : Type} [Finite I] (X : I → C) (f : ∀ i, X i ⟶ T),
      IsColimit (Cofan.mk T f) → Sieve.ofArrows X f ∈ J T) :
    extensiveTopology C ≤ J := by
  intro T R hR
  obtain ⟨I, hI, X, f, ⟨hc⟩, hf⟩ :=
    (extensiveTopology.mem_sieves_iff_contains_colimit_cofan R).mp hR
  exact J.superset_covering ((Sieve.generate_le_iff _ _).mpr (by rintro _ _ ⟨i⟩; exact hf i))
    (h X f hc)

/-- The extensive topology on the schemes over `S` is coarser than the Zariski topology. -/
theorem extensiveTopology_over_le_zariskiTopology_over (S : Scheme.{u}) :
    extensiveTopology (Over S) ≤ Scheme.zariskiTopology.over S := by
  refine extensiveTopology_le_of_ofArrows_mem _ fun X f hc ↦ ?_
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  have hc' := isColimitOfPreserves (Over.forget S) hc
  have h := ofArrows_ι_mem_zariskiTopology_of_isColimit _ _ hc'
  apply Scheme.zariskiTopology.superset_covering _ h
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro V g ⟨i⟩
  exact ⟨_, 𝟙 _, _, ⟨i.as⟩, by simp⟩

/-- The category of étale schemes over `S` is finitary extensive. -/
instance etaleFinitaryExtensive (S : Scheme.{u}) : FinitaryExtensive S.Etale := by
  let P : MorphismProperty Scheme.{u} := @Etale
  change FinitaryExtensive (MorphismProperty.Over P ⊤ S)
  let G := MorphismProperty.Over.forget P ⊤ S
  have : PreservesFiniteLimits G := inferInstance
  have : PreservesLimitsOfShape WalkingCospan (G ⋙ Over.forget S) := inferInstance
  have : PreservesColimitsOfShape (Discrete WalkingPair) G := by
    dsimp [G]
    infer_instance
  have : G.ReflectsIsomorphisms := by
    dsimp [G]
    infer_instance
  exact finitaryExtensive_of_preserves_and_reflects_isomorphism (G ⋙ Over.forget S)

/-- For a sheaf on a topology that is finer than the extensive one, the Čech complexes of a finite
covering and of the coproduct of its members are isomorphic. -/
private theorem isIso_cechComplexMap_coproductRefinement_of_extensiveTopology_le
    {C : Type*} [Category C] [HasFiniteLimits C] [FinitaryExtensive C] {J : GrothendieckTopology C}
    (hJ : extensiveTopology C ≤ J) {T : C} (E : PreZeroHypercover.{w} T) [Finite E.I₀]
    (F : Cᵒᵖ ⥤ Ab.{v}) (hF : Presheaf.IsSheaf J F) :
    IsIso (DCAG.CechSite.cechComplexMap E
      (PreZeroHypercover.singleton.{w} (Sigma.desc E.f))
      (DCAG.CechSite.coproductRefinement E) (F ⋙ AddCommGrpCat.uliftFunctor.{w, v})) := by
  have : PreservesFiniteProducts F :=
    (Presheaf.isSheaf_iff_preservesFiniteProducts F).mp (Presheaf.IsSheaf.of_le hJ hF)
  exact DCAG.CechSite.isIso_cechComplexMap_of_preservesFiniteProducts E _

/-- For a sheaf on the schemes over `S` with a topology that is finer than the Zariski topology, the
Čech complexes of a finite covering and of the disjoint union of its members are isomorphic. -/
@[stacks 03FI "part (3), big site"]
theorem isIso_cechComplexMap_coproductRefinement_over (S : Scheme.{u})
    (J : GrothendieckTopology (Over S)) (hJ : Scheme.zariskiTopology.over S ≤ J) {T : Over S}
    (E : PreZeroHypercover.{w} T) [Finite E.I₀] (F : (Over S)ᵒᵖ ⥤ Ab.{v})
    (hF : Presheaf.IsSheaf J F) :
    IsIso (DCAG.CechSite.cechComplexMap E
      (PreZeroHypercover.singleton.{w} (Sigma.desc E.f))
      (DCAG.CechSite.coproductRefinement E) (F ⋙ AddCommGrpCat.uliftFunctor.{w, v})) := by
  exact isIso_cechComplexMap_coproductRefinement_of_extensiveTopology_le
    ((extensiveTopology_over_le_zariskiTopology_over S).trans hJ) E F hF

/-- The disjoint union of the members of a standard `τ`-covering is affine. -/
@[stacks 03OZ "part (1), big site"]
theorem IsStandardCovering.isAffine_left_sigmaObj (τ : CoveringTopology) (S : Scheme.{u})
    {T : Over S} [IsAffine T.left] (E : PreZeroHypercover.{w} T)
    (h : IsStandardCovering τ (fun i ↦ (E.X i).left) (fun i ↦ (E.f i).left)) :
    letI : Finite E.I₀ := h.finite_index
    IsAffine (∐ E.X).left := by
  have : Finite E.I₀ := h.finite_index
  have : ∀ i, IsAffine (E.X i).left := h.affine_source
  have hc : IsColimit (Cofan.mk ((∐ E.X).left) (fun i ↦ (Sigma.ι E.X i).left)) :=
    (isColimitMapCoconeCofanMkEquiv (Over.forget S) E.X _)
      (isColimitOfPreserves (Over.forget S) (coproductIsCoproduct E.X))
  have e : (∐ fun i ↦ (E.X i).left) ≅ (∐ E.X).left :=
    (coproductIsCoproduct (fun i ↦ (E.X i).left)).coconePointUniqueUpToIso hc
  exact IsAffine.of_isIso e.inv

/-- Open immersions have the property that defines `τ`. -/
theorem isOpenImmersion_le_coveringMorphismProperty (τ : CoveringTopology) :
    (@IsOpenImmersion : MorphismProperty Scheme.{u}) ≤ coveringMorphismProperty τ := by
  cases τ with
  | fppf => intro X Y f _; exact ⟨inferInstance, inferInstance⟩
  | syntomic => intro X Y f _; exact syntomic_of_isOpenImmersion f
  | smooth => intro X Y f _; exact inferInstance
  | etale => intro X Y f _; exact inferInstance
  | zariski => intro X Y f hf; exact hf

/-- The Zariski topology is coarser than `τ`. -/
theorem Scheme.zariskiTopology_le_grothendieckTopology (τ : CoveringTopology) :
    Scheme.zariskiTopology.{u} ≤ Scheme.grothendieckTopology (coveringMorphismProperty τ) :=
  Scheme.grothendieckTopology_monotone (isOpenImmersion_le_coveringMorphismProperty τ)

end AlgebraicGeometry
