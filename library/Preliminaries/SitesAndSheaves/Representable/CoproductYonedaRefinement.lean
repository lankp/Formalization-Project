/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Representable/CoproductYonedaRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaDesc

/-!
# Refinement of a locally surjective family of representable presheaves

If the morphism `∐ h_{U i} ⟶ X` of presheaves of sets on a site is locally surjective, then it
stays so when every `U i` is replaced by a covering of `U i`.

## Main results

* `CategoryTheory.Presheaf.exists_sigmaι_app_eq`: a section of a coproduct of presheaves of sets
  comes from a summand.
* `CategoryTheory.Presheaf.isLocallySurjective_sigmaDesc_refinement`: the refinement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- A section of a coproduct of presheaves of sets comes from one of the summands. -/
theorem exists_sigmaι_app_eq {I : Type v} (F : I → Cᵒᵖ ⥤ Type v) (T : Cᵒᵖ) (s : (∐ F).obj T) :
    ∃ (i : I) (t : (F i).obj T), (Sigma.ι F i).app T t = s := by
  classical
  let e := sigmaObjIso F T ≪≫ Limits.Types.coproductIso fun i ↦ (F i).obj T
  rcases h : e.hom s with ⟨i, t⟩
  refine ⟨i, t, e.toEquiv.injective ?_⟩
  change e.hom ((Sigma.ι F i).app T t) = e.hom s
  rw [h]
  change ((Sigma.ι F i).app T ≫ e.hom) t = _
  simp [e]

/-- Let `f i : h_{U i} ⟶ X` be morphisms of presheaves of sets such that `∐ h_{U i} ⟶ X` is locally
surjective, and let `V i j ⟶ U i` be a covering for every `i`. Then `∐ h_{V i j} ⟶ X` is locally
surjective. -/
theorem isLocallySurjective_sigmaDesc_refinement (J : GrothendieckTopology C) {I : Type v}
    (U : I → C) {X : Cᵒᵖ ⥤ Type v} (f : ∀ i, yoneda.obj (U i) ⟶ X)
    {K : I → Type v} (V : ∀ i, K i → C) (q : ∀ i j, V i j ⟶ U i)
    (hcover : ∀ i, Sieve.generate (Presieve.ofArrows (V i) (q i)) ∈ J (U i))
    (hlocal : IsLocallySurjective J (Sigma.desc f)) :
    IsLocallySurjective J
      (Sigma.desc fun ij : Σ i, K i ↦ yoneda.map (q ij.1 ij.2) ≫ f ij.1) := by
  refine ⟨fun {T} a ↦ J.transitive (hlocal.imageSieve_mem a) _ fun W g ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨i, t, rfl⟩ := exists_sigmaι_app_eq _ (op W) b
  have ht : (f i).app (op W) t = X.map g.op a := by
    rw [← hb, ← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
  refine J.superset_covering ?_ (J.pullback_stable t (hcover i))
  rintro Z k ⟨_, v, _, ⟨j⟩, hv⟩
  refine ⟨(Sigma.ι (fun ij : Σ i, K i ↦ yoneda.obj (V ij.1 ij.2)) ⟨i, j⟩).app (op Z) v, ?_⟩
  rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc, NatTrans.comp_app_apply, op_comp,
    Functor.map_comp_apply, ← ht, ← NatTrans.naturality_apply]
  exact congrArg ((f i).app (op Z)) hv

end CategoryTheory.Presheaf
