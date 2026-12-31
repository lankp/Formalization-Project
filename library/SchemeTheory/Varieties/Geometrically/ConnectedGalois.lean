/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedGalois.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Connectedness after a Galois base change

Let `T ⟶ X` be a morphism of schemes over a field `k` and `K / k` a Galois extension. If the base
change of `T` to `K` is connected and that of `X` is not, then `X` is not connected.

## Main results

* `AlgebraicGeometry.connectedSpace_of_clopen_image`: a topological criterion for connectedness.
* `AlgebraicGeometry.not_connectedSpace_of_galois_baseChange`: the statement above.

## References

* [Stacks Project, Tag 038C](https://stacks.math.columbia.edu/tag/038C)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `i : A → B` be continuous with `A` connected, and let `q : B → C` map clopen sets to clopen
sets, with `C` connected. If every point in the fibre of `q` through a point of `i(A)` lies in
`i(A)`, then `B` is connected. -/
@[sga "3 VIA 2.1.2" "more general"]
lemma connectedSpace_of_clopen_image
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [ConnectedSpace A] [ConnectedSpace C]
    (i : A → B) (q : B → C) (hi : Continuous i)
    (hclopen : ∀ U : Set B, IsClopen U → IsClopen (q '' U))
    (hlift : ∀ (a : A) (b : B), q b = q (i a) → ∃ a' : A, i a' = b) :
    ConnectedSpace B := by
  rw [connectedSpace_iff_clopen]
  obtain ⟨a⟩ : Nonempty A := inferInstance
  refine ⟨⟨i a⟩, fun U hU ↦ ?_⟩
  have himage (V : Set B) (hV : IsClopen V) (h : Set.range i ⊆ V) : V = Set.univ := by
    have hproper : q (i a) ∉ q '' Vᶜ := by
      rintro ⟨b, hb, heq⟩
      obtain ⟨a', rfl⟩ := hlift a b heq
      exact hb (h (Set.mem_range_self a'))
    have hempty : q '' Vᶜ = ∅ :=
      (isClopen_iff.mp (hclopen Vᶜ hV.compl)).resolve_right
        fun he ↦ hproper (he.symm ▸ Set.mem_univ _)
    exact Set.compl_empty_iff.mp (Set.image_eq_empty.mp hempty)
  rcases IsPreconnected.subset_or_subset hU.isOpen hU.compl.isOpen disjoint_compl_right (by simp)
    (isPreconnected_range hi) with h | h
  · exact Or.inr (himage U hU h)
  · exact Or.inl (Set.compl_univ_iff.mp (himage Uᶜ hU.compl h))

/-- Let `T ⟶ X` be a morphism of schemes over `k` and `kbar / k` a Galois extension. If `X` and the
base change of `T` to `kbar` are connected, then so is the base change of `X`. -/
private lemma connectedSpace_baseChange_of_galois
    (k kbar : Type u) [Field k] [Field kbar] [Algebra k kbar] [IsGalois k kbar]
    {T X : Scheme.{u}} (f : T ⟶ X) (p : X ⟶ Spec (.of k)) [ConnectedSpace X]
    [ConnectedSpace (pullback (f ≫ p) (Spec.map <| ofHom <| algebraMap k kbar) : Scheme.{u})] :
    ConnectedSpace (pullback p (Spec.map <| ofHom <| algebraMap k kbar) : Scheme.{u}) := by
  let y : Spec (.of kbar) ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k kbar))
  let q : pullback p y ⟶ X := pullback.fst p y
  let e : pullback f q ≅ pullback (f ≫ p) y := pullbackRightPullbackFstIso p y f
  let i : pullback (f ≫ p) y ⟶ pullback p y := e.inv ≫ pullback.snd f q
  have : IsIntegralHom y :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr ⟨IsGalois.integral k⟩)
  have hpull : IsPullback (pullback.fst (f ≫ p) y) i f q :=
    .of_iso_pullback (by simp [i, q, e]) e.symm (pullbackRightPullbackFstIso_inv_fst p y f) rfl
  refine connectedSpace_of_clopen_image i q i.continuous
    (fun U hU ↦ ⟨q.isClosedMap U hU.isClosed, q.isOpenMap U hU.isOpen⟩) fun a b hab ↦ ?_
  have hqi : f (pullback.fst (f ≫ p) y a) = q (i a) := congrArg (fun g ↦ g a) hpull.w
  have hb : b ∈ q ⁻¹' (f '' {pullback.fst (f ≫ p) y a}) := ⟨_, rfl, hqi.trans hab.symm⟩
  rw [← Scheme.image_preimage_eq_of_isPullback hpull] at hb
  obtain ⟨a', _, ha'⟩ := hb
  exact ⟨a', ha'⟩

/-- Let `kbar / k` be a Galois extension, possibly infinite, and `T ⟶ X` a morphism of schemes over
`k`. If the base change of `T` to `kbar` is connected and that of `X` is not, then `X` is not
connected. -/
@[stacks 038C]
theorem not_connectedSpace_of_galois_baseChange
    (k kbar : Type u) [Field k] [Field kbar] [Algebra k kbar] [IsGalois k kbar]
    {T X : Scheme.{u}} (f : T ⟶ X) (p : X ⟶ Spec (.of k))
    (hT : ConnectedSpace
      ((pullback (f ≫ p) (Spec.map <| ofHom <| algebraMap k kbar)) : Scheme.{u}))
    (hX : ¬ ConnectedSpace
      ((pullback p (Spec.map <| ofHom <| algebraMap k kbar)) : Scheme.{u})) :
    ¬ ConnectedSpace X := fun _ ↦
  hX (connectedSpace_baseChange_of_galois k kbar f p)

end AlgebraicGeometry
