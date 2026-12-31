/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/ReachMapCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Basic

/-!
# The morphism `U' ×_U R ⟶ U` for a coproduct

Let `(U, R, s, t, c)` be a groupoid scheme and `g : U' ⟶ U` a morphism.

## Main results

* `AlgebraicGeometry.reachMap_sigmaDesc_mem`: a property of `s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U` that is
  local on the source holds for `U' = ∐ V i` if it holds for every `V i`.

## References

* [Stacks Project, Tag 02J4](https://stacks.math.columbia.edu/tag/02J4)
* [Stacks Project, Tag 0489](https://stacks.math.columbia.edu/tag/0489)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- Let `P` be a property of morphisms that is local on the source, and `k i : V i ⟶ U'` open
immersions that cover `U'`. If the morphisms `V i ×_{U, t} R ⟶ U` have `P`, then so does `U' ×_{g,
U, t} R ⟶ U`. -/
theorem reachMap_mem_of_jointly_covering {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (G : GroupoidScheme S) {U' : Scheme.{u}}
    (g : U' ⟶ G.objects.left) {I : Type u} {V : I → Scheme.{u}}
    (k : ∀ i, V i ⟶ U') (q : ∀ i, V i ⟶ G.objects.left)
    (hk : ∀ i, IsOpenImmersion (k i)) (hcomp : ∀ i, k i ≫ g = q i)
    (hcov : ∀ x : U', ∃ (i : I) (y : V i), (k i) y = x)
    (hP : ∀ i, P (pullback.snd (q i) G.target.left ≫ G.source.left)) :
    P (pullback.snd g G.target.left ≫ G.source.left) := by
  let 𝒰 : U'.OpenCover := Scheme.Cover.mkOfCovers I V k hcov hk
  refine IsZariskiLocalAtSource.of_openCover (𝒰.pullback₁ (pullback.fst g G.target.left))
    fun i ↦ ?_
  have h := (IsPullback.of_hasPullback (pullback.fst g G.target.left) (k i)).flip.paste_vert
    (IsPullback.of_hasPullback g G.target.left)
  rw [hcomp i] at h
  change P (pullback.fst (pullback.fst g G.target.left) (k i) ≫ _ ≫ _)
  rw [← Category.assoc, ← h.isoPullback_hom_snd, Category.assoc, P.cancel_left_of_respectsIso]
  exact hP i

/-- If `q = g ∘ k`, then `V ×_{q, U, t} R ⟶ U` factors through `U' ×_{g, U, t} R ⟶ U`. -/
theorem exists_comp_reachMap_eq (G : GroupoidScheme S) {U' V : Scheme.{u}}
    (g : U' ⟶ G.objects.left) (k : V ⟶ U') (q : V ⟶ G.objects.left) (hcomp : k ≫ g = q) :
    ∃ c : pullback q G.target.left ⟶ pullback g G.target.left,
      c ≫ pullback.snd g G.target.left ≫ G.source.left =
        pullback.snd q G.target.left ≫ G.source.left := by
  refine ⟨pullback.lift (pullback.fst q G.target.left ≫ k)
    (pullback.snd q G.target.left) ?_, ?_⟩
  · rw [Category.assoc, hcomp]
    exact pullback.condition
  · rw [← Category.assoc, pullback.lift_snd]

/-- The morphism `g : U' ⟶ U` factors through `U' ×_{g, U, t} R ⟶ U`. -/
theorem exists_section_comp_reachMap_eq (G : GroupoidScheme S) {U' : Scheme.{u}}
    (g : U' ⟶ G.objects.left) :
    ∃ e : U' ⟶ pullback g G.target.left,
      e ≫ pullback.snd g G.target.left ≫ G.source.left = g := by
  refine ⟨pullback.lift (𝟙 U') (g ≫ G.identity.left) ?_, ?_⟩
  · rw [Category.id_comp, Category.assoc, identity_left_comp_target_left G, Category.comp_id]
  · rw [← Category.assoc, pullback.lift_snd, Category.assoc,
      identity_left_comp_source_left G, Category.comp_id]

/-- An open that contains all finite type points of a scheme is the whole scheme. -/
theorem Scheme.Opens.eq_top_of_finiteTypePoints_subset {X : Scheme.{u}} {W : X.Opens}
    (h : X.finiteTypePoints ⊆ (W : Set X)) : W = ⊤ := by
  by_contra hW
  have hne : ((W : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro htop
    exact hW (TopologicalSpace.Opens.ext (by simpa using htop))
  obtain ⟨x, hxc, hxft⟩ :=
    inter_finiteTypePoints_nonempty (W.2.isClosed_compl).isLocallyClosed hne
  exact hxc (h hxft)

/-- Let `q i = g ∘ k i`. If the images of `V i ×_{q i, U, t} R ⟶ U` cover `U`, then `U' ×_{g, U, t}
R ⟶ U` is surjective. -/
theorem surjective_reachMap_of_jointly_covering (G : GroupoidScheme S) {U' : Scheme.{u}}
    (g : U' ⟶ G.objects.left) {I : Type u} {V : I → Scheme.{u}}
    (k : ∀ i, V i ⟶ U') (q : ∀ i, V i ⟶ G.objects.left) (hcomp : ∀ i, k i ≫ g = q i)
    (hcov : ∀ x : ↥G.objects.left, ∃ (i : I) (y : ↥(pullback (q i) G.target.left)),
      (pullback.snd (q i) G.target.left ≫ G.source.left) y = x) :
    Surjective (pullback.snd g G.target.left ≫ G.source.left) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hcov x
  obtain ⟨c, hc⟩ := exists_comp_reachMap_eq G g (k i) (q i) (hcomp i)
  exact ⟨c y, (congrArg (fun k ↦ k y) hc).trans hy⟩

/-- Let `P` be a property of morphisms that is local on the source. If the morphisms `V i ×_{q i, U,
t} R ⟶ U` have `P`, then so does `(∐ V i) ×_{U, t} R ⟶ U`. -/
theorem reachMap_sigmaDesc_mem {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (G : GroupoidScheme S) {I : Type u} {V : I → Scheme.{u}}
    [Small.{u} I] (q : ∀ i, V i ⟶ G.objects.left)
    (hP : ∀ i, P (pullback.snd (q i) G.target.left ≫ G.source.left)) :
    P (pullback.snd (Sigma.desc q) G.target.left ≫ G.source.left) :=
  reachMap_mem_of_jointly_covering G (Sigma.desc q) (fun i ↦ Sigma.ι V i) q
    (fun _ ↦ inferInstance) (fun i ↦ Sigma.ι_comp_desc _ _) (fun x ↦ by
      obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk V).surjective x
      exact ⟨i, y, (sigmaMk_mk V i y).symm.trans hy⟩) hP

end AlgebraicGeometry
