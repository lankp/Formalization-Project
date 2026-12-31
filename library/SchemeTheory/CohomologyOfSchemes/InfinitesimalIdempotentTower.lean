/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalIdempotentTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.InfinitesimalNeighbourhood

/-!
# Idempotent functions on the infinitesimal neighbourhoods of a fibre

Let `f : X ⟶ Y` be a morphism of schemes, `y ∈ Y` and `Xₙ` the infinitesimal neighbourhoods of the
fibre `X_y`.  For `n ≥ 1` they have the same underlying space as the fibre.  Hence an idempotent
function on `X_y` is the first member of a compatible system of idempotent functions on the `Xₙ`.

## Main definitions

* `infinitesimalIdempotent`: this system.

## Main results

* `exists_isIdempotentElem_appTop_eq_of_isHomeomorph`: idempotent functions lift along a
  homeomorphism.
* `isHomeomorph_infinitesimalTransition`: the morphism `Xₙ ⟶ Xₘ` is a homeomorphism for `1 ≤ n ≤ m`.
* `infinitesimalIdempotent_restrict`, `infinitesimalIdempotent_zero`: the system is compatible and
  starts with the given function.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02OD, 0G7X
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Topology

universe u

namespace DCAG.FormalFunctions

/-! ### Idempotent functions -/

/-- If a scheme is the disjoint union of two opens `U` and `V`, then there is an idempotent function
that is `1` on `U` and `0` on `V`. -/
theorem exists_isIdempotentElem_res_eq_one_res_eq_zero (X : Scheme.{u})
    (U V : X.Opens) (hcover : ⊤ ≤ U ⊔ V) (hdisj : U ⊓ V = ⊥) :
    ∃ a : Γ(X, ⊤), IsIdempotentElem a ∧
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a = 1 ∧
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom a = 0 := by
  let W : Bool → X.Opens := fun b ↦ if b then V else U
  have hW : ⊤ ≤ iSup W := by
    rw [IsConcreteLE.le_iff]
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, by simpa [W] using hxU⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, by simpa [W] using hxV⟩
  let sf : (b : Bool) → Γ(X, W b) := fun b ↦ if b then 0 else 1
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W sf := by
    intro i j
    cases i <;> cases j
    · exact (map_one _).trans (map_one _).symm
    · have hsub : Subsingleton (Γ(X, W false ⊓ W true)) := by
        simpa [W] using (show Subsingleton (Γ(X, U ⊓ V)) by rw [hdisj]; infer_instance)
      exact Subsingleton.elim _ _
    · have hsub : Subsingleton (Γ(X, W true ⊓ W false)) := by
        simpa [W] using
          (show Subsingleton (Γ(X, V ⊓ U)) by rw [inf_comm, hdisj]; infer_instance)
      exact Subsingleton.elim _ _
    · exact (map_zero _).trans (map_zero _).symm
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing'
    (U := W) (V := ⊤) (iUV := fun _ ↦ homOfLE le_top) hW sf hcompat
  refine ⟨a, ?_, ha false, ha true⟩
  change a * a = a
  refine X.sheaf.eq_of_locally_eq' W ⊤ (fun _ ↦ homOfLE le_top) hW _ _ fun b ↦ ?_
  rw [map_mul, ha b]
  cases b
  · exact one_mul _
  · exact zero_mul _

/-- An idempotent function `e` is `1` where it is invertible. -/
theorem res_basicOpen_eq_one_of_isIdempotentElem (X : Scheme.{u}) (e : Γ(X, ⊤))
    (he : IsIdempotentElem e) :
    (X.presheaf.map (homOfLE (X.basicOpen_le e)).op).hom e = 1 := by
  exact (IsIdempotentElem.iff_eq_one_of_isUnit
    (X.toRingedSpace.isUnit_res_basicOpen e)).mp (he.map _)

/-- An idempotent function `e` is `0` where `1 - e` is invertible. -/
theorem res_basicOpen_one_sub_eq_zero_of_isIdempotentElem (X : Scheme.{u}) (e : Γ(X, ⊤))
    (he : IsIdempotentElem e) :
    (X.presheaf.map (homOfLE (X.basicOpen_le (1 - e))).op).hom e = 0 := by
  have h := res_basicOpen_eq_one_of_isIdempotentElem X (1 - e) he.one_sub
  rw [map_sub, map_one] at h
  have h' : (1 : Γ(X, X.basicOpen (1 - e))) -
      (X.presheaf.map (homOfLE (X.basicOpen_le (1 - e))).op).hom e = 1 := h
  linear_combination (norm := ring_nf) -h'

/-- The opens where `e` and `1 - e` are invertible cover the scheme. -/
theorem top_le_basicOpen_sup_basicOpen_one_sub (X : Scheme.{u}) (e : Γ(X, ⊤)) :
    ⊤ ≤ X.basicOpen e ⊔ X.basicOpen (1 - e) := by
  calc (⊤ : X.Opens) = X.basicOpen (1 : Γ(X, ⊤)) := by rw [X.basicOpen_one]
    _ = X.basicOpen (e + (1 - e)) := by congr 1; ring
    _ ≤ X.basicOpen e ⊔ X.basicOpen (1 - e) := X.basicOpen_add_le e (1 - e)

/-- For an idempotent function `e` the opens where `e` and `1 - e` are invertible are disjoint. -/
theorem basicOpen_inf_basicOpen_one_sub_of_isIdempotentElem (X : Scheme.{u})
    (e : Γ(X, ⊤)) (he : IsIdempotentElem e) :
    X.basicOpen e ⊓ X.basicOpen (1 - e) = ⊥ := by
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rw [← X.basicOpen_mul, hmul, X.basicOpen_zero]

/-- For a morphism `i : Z ⟶ W` and opens `T ⊆ i⁻¹(S)`, the restriction to `T` of the inverse image
of a global function `b` is the inverse image of the restriction of `b` to `S`. -/
private theorem res_appTop_apply {Z W : Scheme.{u}} (i : Z ⟶ W) {T : Z.Opens} {S : W.Opens}
    (h : T ≤ i ⁻¹ᵁ S) (b : Γ(W, ⊤)) :
    (Z.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op).hom (i.appTop.hom b) =
      (i.appLE S T h).hom ((W.presheaf.map (homOfLE (le_top : S ≤ ⊤)).op).hom b) := by
  change (i.appLE ⊤ T le_top).hom b = _
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (f := i) (e := h) (homOfLE (le_top : S ≤ ⊤)).op) b).symm

/-- If `i : Z ⟶ W` is a homeomorphism on the underlying spaces, then every idempotent function on
`Z` is the inverse image of an idempotent function on `W`. -/
theorem exists_isIdempotentElem_appTop_eq_of_isHomeomorph {Z W : Scheme.{u}} (i : Z ⟶ W)
    (hi : IsHomeomorph i.base) (e : Γ(Z, ⊤)) (he : IsIdempotentElem e) :
    ∃ a : Γ(W, ⊤), IsIdempotentElem a ∧ i.appTop.hom a = e := by
  let φ := (hi.homeomorph i.base).opensCongr
  have hpre (T : Z.Opens) : i ⁻¹ᵁ (φ T) = T := φ.symm_apply_apply T
  let U := Z.basicOpen e
  let V := Z.basicOpen (1 - e)
  have hcover : ⊤ ≤ U ⊔ V := top_le_basicOpen_sup_basicOpen_one_sub Z e
  have hdisj : U ⊓ V = ⊥ := basicOpen_inf_basicOpen_one_sub_of_isIdempotentElem Z e he
  obtain ⟨a, ha, haU, haV⟩ := exists_isIdempotentElem_res_eq_one_res_eq_zero W (φ U) (φ V)
    (by rw [← map_sup, top_le_iff.1 hcover, map_top]) (by rw [← map_inf, hdisj, map_bot])
  refine ⟨a, ha, Z.sheaf.eq_of_locally_eq₂ (homOfLE (le_top : U ≤ ⊤))
    (homOfLE (le_top : V ≤ ⊤)) hcover _ _ ?_ ?_⟩
  · refine Eq.trans ?_ (res_basicOpen_eq_one_of_isIdempotentElem Z e he).symm
    exact (res_appTop_apply i (hpre U).ge a).trans (by rw [haU, map_one])
  · refine Eq.trans ?_ (res_basicOpen_one_sub_eq_zero_of_isIdempotentElem Z e he).symm
    exact (res_appTop_apply i (hpre V).ge a).trans (by rw [haV, map_zero])

/-! ### The space of an infinitesimal neighbourhood -/

/-- For `n ≥ 1` every point of `Spec (𝒪_{Y,y} / 𝔪ⁿ)` maps to the closed point of `Spec 𝒪_{Y,y}`. -/
theorem specMap_toStalkQuotient_eq_closedPoint {Y : Scheme.{u}} (y : Y) {n : ℕ}
    (hn : 0 < n) (p : Spec (stalkQuotient y n)) :
    (Spec.map (toStalkQuotient y n)).base p =
      IsLocalRing.closedPoint (Y.presheaf.stalk y) := by
  have hmax : (stalkMaximalIdeal y).IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  have hqRing : Set.range (PrimeSpectrum.comap
      (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n))) =
      {IsLocalRing.closedPoint (Y.presheaf.stalk y)} := by
    rw [range_comap_of_surjective (R := Y.presheaf.stalk y)
        (S := Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ n)
        (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n)) Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ (Nat.ne_of_gt hn),
      PrimeSpectrum.zeroLocus_eq_singleton]
    rfl
  have hp : PrimeSpectrum.comap (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n)) p ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n))) := ⟨p, rfl⟩
  rw [hqRing] at hp
  exact hp

/-- For `n ≥ 1` the image of `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Y` is `{y}`. -/
theorem range_infinitesimalBase {Y : Scheme.{u}} (y : Y) {n : ℕ} (hn : 0 < n) :
    Set.range (infinitesimalBase y n).base = {y} := by
  have hne : stalkMaximalIdeal y ^ n ≠ ⊤ := by
    intro h
    have h1 : (⊤ : Ideal (Y.presheaf.stalk y)) ≤ stalkMaximalIdeal y := by
      rw [← h]
      exact Ideal.pow_le_self (Nat.ne_of_gt hn)
    exact (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk y)).ne_top
      (le_antisymm le_top h1)
  have : Nontrivial (Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ n) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ n) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n))
      Ideal.Quotient.mk_surjective
  have hbase : ∀ p : Spec (stalkQuotient y n), (infinitesimalBase y n).base p = y := by
    intro p
    change (Y.fromSpecStalk y).base ((Spec.map (toStalkQuotient y n)).base p) = y
    rw [specMap_toStalkQuotient_eq_closedPoint y hn p]
    exact Y.fromSpecStalk_closedPoint
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨IsLocalRing.closedPoint (stalkQuotient y n), hbase _⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hbase p

/-- For `n ≥ 1` the image of `Xₙ ⟶ X` is the fibre. -/
theorem range_infinitesimalι {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) {n : ℕ} (hn : 0 < n) :
    Set.range (infinitesimalι f y n).base = Set.range (f.fiberι y).base := by
  rw [Scheme.Pullback.range_fst, range_infinitesimalBase y hn, Scheme.Hom.range_fiberι]

/-- For `1 ≤ n ≤ m` the morphism `Xₙ ⟶ Xₘ` is a homeomorphism on the underlying spaces. -/
theorem isHomeomorph_infinitesimalTransition {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    {n m : ℕ} (h : n ≤ m) (hn : 0 < n) (hm : 0 < m) :
    IsHomeomorph (infinitesimalTransition f y h).base := by
  have hcomp : ∀ x, (infinitesimalι f y m).base ((infinitesimalTransition f y h).base x) =
      (infinitesimalι f y n).base x := fun x ↦
    congrArg (fun k : Scheme.Hom _ _ ↦ k.base x) (infinitesimalTransition_ι f y h)
  have hcompFn : (infinitesimalι f y m).base ∘ (infinitesimalTransition f y h).base =
      (infinitesimalι f y n).base := funext hcomp
  have hembN : IsEmbedding (infinitesimalι f y n).base := (infinitesimalι f y n).isEmbedding
  have hembM : IsEmbedding (infinitesimalι f y m).base := (infinitesimalι f y m).isEmbedding
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, fun z ↦ ?_⟩
  · exact IsEmbedding.of_comp (infinitesimalTransition f y h).continuous
      (infinitesimalι f y m).continuous (hcompFn ▸ hembN)
  · have hrange : Set.range (infinitesimalι f y n).base =
        Set.range (infinitesimalι f y m).base :=
      (range_infinitesimalι f y hn).trans (range_infinitesimalι f y hm).symm
    obtain ⟨x, hx⟩ : (infinitesimalι f y m).base z ∈ Set.range (infinitesimalι f y n).base := by
      rw [hrange]; exact ⟨z, rfl⟩
    exact ⟨x, hembM.injective ((hcomp x).trans hx)⟩

/-! ### The system of idempotent functions -/

/-- An idempotent function on `Xₙ₊₂` that extends a given one on `Xₙ₊₁`. -/
def infinitesimalIdempotentStep {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (n : ℕ)
    (a : Γ(infinitesimalNeighbourhood f y (n + 1), ⊤)) (ha : IsIdempotentElem a) :
    Γ(infinitesimalNeighbourhood f y (n + 2), ⊤) :=
  (exists_isIdempotentElem_appTop_eq_of_isHomeomorph
    (infinitesimalTransition f y (Nat.le_succ (n + 1)))
    (isHomeomorph_infinitesimalTransition f y (Nat.le_succ (n + 1)) n.succ_pos
      (n + 1).succ_pos) a ha).choose

/-- The chosen function on `Xₙ₊₂` is idempotent and restricts to the given one. -/
private theorem infinitesimalIdempotentStep_spec {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (n : ℕ)
    (a : Γ(infinitesimalNeighbourhood f y (n + 1), ⊤)) (ha : IsIdempotentElem a) :
    IsIdempotentElem (infinitesimalIdempotentStep f y n a ha) ∧
      (infinitesimalTransition f y (Nat.le_succ (n + 1))).appTop.hom
        (infinitesimalIdempotentStep f y n a ha) = a :=
  (exists_isIdempotentElem_appTop_eq_of_isHomeomorph
    (infinitesimalTransition f y (Nat.le_succ (n + 1)))
    (isHomeomorph_infinitesimalTransition f y (Nat.le_succ (n + 1)) n.succ_pos
      (n + 1).succ_pos) a ha).choose_spec

/-- The chosen function on `Xₙ₊₂` is idempotent. -/
theorem infinitesimalIdempotentStep_isIdempotentElem {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (n : ℕ) (a : Γ(infinitesimalNeighbourhood f y (n + 1), ⊤))
    (ha : IsIdempotentElem a) : IsIdempotentElem (infinitesimalIdempotentStep f y n a ha) :=
  (infinitesimalIdempotentStep_spec f y n a ha).1

/-- The chosen function on `Xₙ₊₂` restricts to the given one on `Xₙ₊₁`. -/
theorem infinitesimalIdempotentStep_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (n : ℕ)
    (a : Γ(infinitesimalNeighbourhood f y (n + 1), ⊤)) (ha : IsIdempotentElem a) :
    (infinitesimalTransition f y (Nat.le_succ (n + 1))).appTop.hom
      (infinitesimalIdempotentStep f y n a ha) = a :=
  (infinitesimalIdempotentStep_spec f y n a ha).2

/-- The compatible system of idempotent functions on the `Xₙ₊₁` given by an idempotent function on
the fibre. -/
def infinitesimalIdempotent {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (e : Γ(f.fiber y, ⊤))
    (he : IsIdempotentElem e) :
    (n : ℕ) → {a : Γ(infinitesimalNeighbourhood f y (n + 1), ⊤) // IsIdempotentElem a}
  | 0 => ⟨(fiberIsoInfinitesimalNeighbourhoodOne f y).inv.appTop.hom e, by
      change _ * _ = _
      rw [← map_mul]
      exact congrArg (fiberIsoInfinitesimalNeighbourhoodOne f y).inv.appTop.hom he⟩
  | n + 1 =>
      ⟨infinitesimalIdempotentStep f y n (infinitesimalIdempotent f y e he n).1
        (infinitesimalIdempotent f y e he n).2,
       infinitesimalIdempotentStep_isIdempotentElem f y n
         (infinitesimalIdempotent f y e he n).1 (infinitesimalIdempotent f y e he n).2⟩

/-- The system of idempotent functions is compatible with the restrictions. -/
theorem infinitesimalIdempotent_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (e : Γ(f.fiber y, ⊤)) (he : IsIdempotentElem e) (n : ℕ) :
    (infinitesimalTransition f y (Nat.le_succ (n + 1))).appTop.hom
        (infinitesimalIdempotent f y e he (n + 1)).1 =
      (infinitesimalIdempotent f y e he n).1 :=
  infinitesimalIdempotentStep_appTop f y n (infinitesimalIdempotent f y e he n).1
    (infinitesimalIdempotent f y e he n).2

/-- The first member of the system is the given function on the fibre. -/
theorem infinitesimalIdempotent_zero {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (e : Γ(f.fiber y, ⊤)) (he : IsIdempotentElem e) :
    (fiberIsoInfinitesimalNeighbourhoodOne f y).hom.appTop.hom
        (infinitesimalIdempotent f y e he 0).1 = e := by
  have hh : (fiberIsoInfinitesimalNeighbourhoodOne f y).inv.appTop ≫
      (fiberIsoInfinitesimalNeighbourhoodOne f y).hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  exact congr($(hh).hom e)

end DCAG.FormalFunctions

end
