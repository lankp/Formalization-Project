/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SetTheory.OpenCover
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The size of a fibre product of schemes

## Main results

* `AlgebraicGeometry.Scheme.size_pullback_le`: `size (X ×_S Y) ≤ max (size X) (size Y)`.
* `Cardinal.mk_tensorProduct_le`: a bound for the cardinality of a tensor product.

## References

* [Stacks Project, Tag 04T6](https://stacks.math.columbia.edu/tag/04T6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal TopologicalSpace

universe u

namespace Cardinal

/-- A tensor product `M ⊗[R] N` has cardinality at most `max ℵ₀ (max #M #N)`. -/
lemma mk_tensorProduct_le {R : Type u} [CommSemiring R] {M : Type u} [AddCommMonoid M] [Module R M]
    {N : Type u} [AddCommMonoid N] [Module R N] :
    #(TensorProduct R M N) ≤ max ℵ₀ (max #M #N) := by
  have hsurj : Function.Surjective
      fun l : List (M × N) ↦ (l.map fun (m, n) ↦ m ⊗ₜ[R] n).sum := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m n => exact ⟨[(m, n)], by simp⟩
    | add x y hx hy =>
      obtain ⟨lx, rfl⟩ := hx
      obtain ⟨ly, rfl⟩ := hy
      exact ⟨lx ++ ly, by simp⟩
  calc #(TensorProduct R M N) ≤ #(List (M × N)) := mk_le_of_surjective hsurj
    _ ≤ max ℵ₀ #(M × N) := mk_list_le_max _
    _ ≤ max ℵ₀ (max #M #N) := by
      rw [mk_prod, lift_id, lift_id]
      exact max_le (le_max_left _ _)
        ((mul_le_max _ _).trans (max_le (le_max_right _ _) (le_max_left _ _)))

end Cardinal

namespace AlgebraicGeometry

/-- Let `κ` be an infinite cardinal that bounds the rings of global sections of the affine schemes
`A` and `B`. It bounds the ring of global sections of their fibre product over an affine scheme.
-/
private lemma Scheme.mk_sections_top_pullback_le {A B Sc : Scheme.{u}} [IsAffine A] [IsAffine B]
    [IsAffine Sc] (f' : A ⟶ Sc) (g' : B ⟶ Sc) (κ : Cardinal.{u}) (hκ0 : ℵ₀ ≤ κ)
    (hA : #Γ(A, ⊤) ≤ κ) (hB : #Γ(B, ⊤) ≤ κ) : #Γ(pullback f' g', ⊤) ≤ κ := by
  have hspec : IsPullback
      (pullback.fst f' g' ≫ A.isoSpec.hom) (pullback.snd f' g' ≫ B.isoSpec.hom)
      (Spec.map f'.appTop) (Spec.map g'.appTop) :=
    (IsPullback.of_hasPullback f' g').of_iso (Iso.refl _) A.isoSpec B.isoSpec Sc.isoSpec
      (by simp) (by simp) (Scheme.isoSpec_hom_naturality f').symm
      (Scheme.isoSpec_hom_naturality g').symm
  let : Algebra Γ(Sc, ⊤) Γ(A, ⊤) := f'.appTop.hom.toAlgebra
  let : Algebra Γ(Sc, ⊤) Γ(B, ⊤) := g'.appTop.hom.toAlgebra
  have hfmap : CommRingCat.ofHom (algebraMap Γ(Sc, ⊤) Γ(A, ⊤)) = f'.appTop := by
    ext x
    rfl
  have hgmap : CommRingCat.ofHom (algebraMap Γ(Sc, ⊤) Γ(B, ⊤)) = g'.appTop := by
    ext x
    rfl
  let TT := TensorProduct (Γ(Sc, ⊤) : CommRingCat).carrier
      (Γ(A, ⊤) : CommRingCat).carrier (Γ(B, ⊤) : CommRingCat).carrier
  have iso2 : pullback (Spec.map f'.appTop) (Spec.map g'.appTop) ≅ Spec (CommRingCat.of TT) :=
    hfmap ▸ hgmap ▸ pullbackSpecIso Γ(Sc, ⊤) Γ(A, ⊤) Γ(B, ⊤)
  set φ := hspec.isoIsPullback _ _
    (IsPullback.of_hasPullback (Spec.map f'.appTop) (Spec.map g'.appTop)) ≪≫ iso2
  have isoΓ : Γ(pullback f' g', ⊤) ≅ CommRingCat.of TT :=
    (Scheme.Γ.mapIso φ.op).symm ≪≫ Scheme.ΓSpecIso _
  exact (mk_congr isoΓ.commRingCatIsoToRingEquiv.toEquiv).trans_le
    (mk_tensorProduct_le.trans (max_le hκ0 (max_le hA hB)))

/-- Let the opens `U ⊆ X` and `V ⊆ Y` lie over the open `S₀ ⊆ S`. The fibre product of `U` and `V`
over `S` is their fibre product over `S₀`. -/
lemma exists_isoPullback_of_le_preimage {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} {S₀ : S.Opens} (hU : U ≤ f ⁻¹ᵁ S₀) (hV : V ≤ g ⁻¹ᵁ S₀) :
    ∃ (f' : U.toScheme ⟶ S₀.toScheme) (g' : V.toScheme ⟶ S₀.toScheme),
      Nonempty (pullback f' g' ≅ pullback (U.ι ≫ f) (V.ι ≫ g)) := by
  have h : IsPullback (pullback.fst (f.resLE S₀ U hU) (g.resLE S₀ V hV)) (pullback.snd _ _)
      (f.resLE S₀ U hU ≫ S₀.ι) (g.resLE S₀ V hV ≫ S₀.ι) :=
    .of_isLimit (pullbackIsPullbackOfCompMono _ _ S₀.ι)
  rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at h
  exact ⟨_, _, ⟨h.isoPullback⟩⟩

/-- The image in `X ×_S Y` of the fibre product of opens `U ⊆ X` and `V ⊆ Y` is the intersection
of the preimages of `U` and `V`. -/
lemma Scheme.Pullback.opensRange_map_ι {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (U : X.Opens) (V : Y.Opens) :
    (pullback.map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 S) (by simp) (by simp)).opensRange
      = pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V := by
  refine Opens.ext ((Scheme.Pullback.range_map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 S) (by simp)
    (by simp)).trans ?_)
  simp

/-- Let `U ⊆ X` and `V ⊆ Y` be open. The sections of `X ×_S Y` over the intersection of the
preimages of `U` and `V` have the cardinality of the global sections of the fibre product of `U`
and `V` over `S`. -/
lemma Scheme.mk_sections_inf_preimage_eq {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (U : X.Opens) (V : Y.Opens) :
    #Γ(pullback f g, pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)
      = #Γ(pullback (U.ι ≫ f) (V.ι ≫ g), ⊤) :=
  have hmtop : (pullback.map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 S) (by simp) (by simp)) ''ᵁ ⊤
      = pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V :=
    (Opens.ext (by simp [Scheme.Hom.opensRange])).trans (Scheme.Pullback.opensRange_map_ι f g U V)
  mk_congr ((pullback f g).presheaf.mapIso (eqToIso hmtop).op ≪≫
    Scheme.Hom.appIso _ ⊤).commRingCatIsoToRingEquiv.toEquiv

/-- Let the affine opens `U ⊆ X` and `V ⊆ Y` lie over an affine open of `S`. The intersection of
their preimages in `X ×_S Y` is affine. -/
lemma isAffineOpen_inf_preimage {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} {S₀ : S.Opens}
    [IsAffine U.toScheme] [IsAffine V.toScheme] [IsAffine S₀.toScheme]
    (hU : U ≤ f ⁻¹ᵁ S₀) (hV : V ≤ g ⁻¹ᵁ S₀) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  obtain ⟨f', g', ⟨e⟩⟩ := exists_isoPullback_of_le_preimage f g hU hV
  have : IsAffine (pullback (U.ι ≫ f) (V.ι ≫ g)) :=
    (IsAffine.iff_of_isIso e.hom).mp inferInstance
  rw [← Scheme.Pullback.opensRange_map_ι f g U V]
  exact isAffineOpen_opensRange _

/-- Let the affine opens `U ⊆ X` and `V ⊆ Y` lie over an affine open of `S`, and let `κ` be an
infinite cardinal that bounds `#Γ(X, U)` and `#Γ(Y, V)`. It bounds the sections of `X ×_S Y` over
the intersection of the preimages of `U` and `V`. -/
lemma Scheme.mk_sections_inf_preimage_le {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} {S₀ : S.Opens}
    [IsAffine U.toScheme] [IsAffine V.toScheme] [IsAffine S₀.toScheme]
    (hU : U ≤ f ⁻¹ᵁ S₀) (hV : V ≤ g ⁻¹ᵁ S₀) (κ : Cardinal.{u}) (hκ0 : ℵ₀ ≤ κ)
    (hUcard : #Γ(X, U) ≤ κ) (hVcard : #Γ(Y, V) ≤ κ) :
    #Γ(pullback f g, pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) ≤ κ := by
  obtain ⟨f', g', ⟨e⟩⟩ := exists_isoPullback_of_le_preimage f g hU hV
  rw [Scheme.mk_sections_inf_preimage_eq f g U V]
  refine (mk_congr (Scheme.Γ.mapIso e.op).commRingCatIsoToRingEquiv.toEquiv).trans_le ?_
  exact Scheme.mk_sections_top_pullback_le f' g' κ hκ0
    ((mk_congr U.topIso.commRingCatIsoToRingEquiv.toEquiv).trans_le hUcard)
    ((mk_congr V.topIso.commRingCatIsoToRingEquiv.toEquiv).trans_le hVcard)

/-- Every point of `X ×_S Y` lies over basic opens of affine opens of `X` and of `Y` that lie over
one affine open of `S`. -/
lemma exists_basicOpen_mem_inf_preimage {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (x : (pullback f g : Scheme.{u})) :
    ∃ (U : X.affineOpens) (a : Γ(X, U.1)) (V : Y.affineOpens) (b : Γ(Y, V.1))
        (S₀ : S.affineOpens), X.basicOpen a ≤ f ⁻¹ᵁ S₀.1 ∧ Y.basicOpen b ≤ g ⁻¹ᵁ S₀.1 ∧
      (pullback.fst f g).base x ∈ X.basicOpen a ∧ (pullback.snd f g).base x ∈ Y.basicOpen b := by
  have hfg : f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
    simpa [Scheme.Hom.comp_base] using
      congrArg (fun n : pullback f g ⟶ S ↦ n.base x) (pullback.condition (f := f) (g := g))
  obtain ⟨S₀, hS₀aff, hfpxS₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := S) (x := f.base ((pullback.fst f g).base x)) (U := ⊤) (Opens.mem_top _)
  obtain ⟨U, hUaff, hpxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := (pullback.fst f g).base x) (U := ⊤) (Opens.mem_top _)
  obtain ⟨a, haleq, hpxDa⟩ :=
    hUaff.exists_basicOpen_le (V := f ⁻¹ᵁ S₀) ⟨(pullback.fst f g).base x, hfpxS₀⟩ hpxU
  obtain ⟨V, hVaff, hqxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (x := (pullback.snd f g).base x) (U := ⊤) (Opens.mem_top _)
  have hqxpre : (pullback.snd f g).base x ∈ g ⁻¹ᵁ S₀ :=
    show g.base ((pullback.snd f g).base x) ∈ S₀ from hfg ▸ hfpxS₀
  obtain ⟨b, hbleq, hqxDb⟩ :=
    hVaff.exists_basicOpen_le (V := g ⁻¹ᵁ S₀) ⟨(pullback.snd f g).base x, hqxpre⟩ hqxV
  exact ⟨⟨U, hUaff⟩, a, ⟨V, hVaff⟩, b, ⟨S₀, hS₀aff⟩, haleq, hbleq, hpxDa, hqxDb⟩

/-- The size of a fibre product of schemes is at most the maximum of the sizes of the two factors.
-/
@[stacks 04T6]
theorem Scheme.size_pullback_le {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    Scheme.size (pullback f g) ≤ max (Scheme.size X) (Scheme.size Y) := by
  have hX := le_max_left X.size Y.size
  have hY := le_max_right X.size Y.size
  set κ := max X.size Y.size
  have hκ : ℵ₀ ≤ κ := X.aleph0_le_size.trans hX
  let I : Type u := {p : X.affineOpens × Y.affineOpens // ∃ S₀ : S.affineOpens,
    p.1.1 ≤ f ⁻¹ᵁ S₀.1 ∧ p.2.1 ≤ g ⁻¹ᵁ S₀.1}
  have key (i : I) : IsAffineOpen (pullback.fst f g ⁻¹ᵁ i.1.1.1 ⊓ pullback.snd f g ⁻¹ᵁ i.1.2.1) ∧
      #Γ(pullback f g, pullback.fst f g ⁻¹ᵁ i.1.1.1 ⊓ pullback.snd f g ⁻¹ᵁ i.1.2.1) ≤ κ := by
    obtain ⟨⟨U, V⟩, S₀, hU, hV⟩ := i
    have : IsAffine U.1.toScheme := U.2
    have : IsAffine V.1.toScheme := V.2
    have : IsAffine S₀.1.toScheme := S₀.2
    exact ⟨isAffineOpen_inf_preimage f g hU hV, Scheme.mk_sections_inf_preimage_le f g hU hV κ hκ
      ((X.mk_sections_le_size U).trans hX) ((Y.mk_sections_le_size V).trans hY)⟩
  refine Scheme.size_le_of_affineCover (fun i : I ↦ ⟨_, (key i).1⟩) (eq_top_iff.2 fun x _ ↦ ?_) hκ
    ((mk_subtype_le _).trans ?_) fun i ↦ (key i).2
  · obtain ⟨U, a, V, b, S₀, ha, hb, hxa, hxb⟩ := exists_basicOpen_mem_inf_preimage f g x
    exact Opens.mem_iSup.2
      ⟨⟨⟨⟨_, U.2.basicOpen a⟩, ⟨_, V.2.basicOpen b⟩⟩, S₀, ha, hb⟩, hxa, hxb⟩
  · rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' (X.mk_affineOpens_le_size.trans hX)
      (Y.mk_affineOpens_le_size.trans hY)).trans_eq (mul_eq_self hκ)

/-- The sections of `X ×_S Y` over an affine open number at most `max (size X) (size Y)`. -/
theorem Scheme.mk_sections_pullback_le {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (W : (pullback f g).affineOpens) :
    #Γ(pullback f g, W.1) ≤ max (Scheme.size X) (Scheme.size Y) :=
  (Scheme.mk_sections_le_size _ W).trans (Scheme.size_pullback_le f g)

end AlgebraicGeometry
