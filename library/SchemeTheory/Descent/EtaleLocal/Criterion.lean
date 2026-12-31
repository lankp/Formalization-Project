/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.EtaleLocal.Defs
public import SchemeTheory.Descent.LocalOnSource.Precomposition
public import SchemeTheory.Descent.LocalOnTarget.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# A criterion for being étale local on source and target

## Main results

* `AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_of_isLocalAtSource_isLocalAtTarget`: a property
  that is étale local on the source, étale local on the target and preserved by postcomposition with
  open immersions is étale local on source and target.

## References

* [Stacks Project, Tag 04R2](https://stacks.math.columbia.edu/tag/04R2)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- A property preserved by postcomposition with open immersions is preserved by postcomposition
with universally injective étale morphisms. -/
private theorem postcomp_universallyInjective_etale
    (P : MorphismProperty Scheme.{u})
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z)
    [Etale g] [UniversallyInjective g] : P (f ≫ g) :=
  ‹P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})›.postcomp g
    (isOpenImmersion_of_etale_universallyInjective g) f hf

/-- An étale morphism from an affine scheme has universally bounded fibres. -/
private theorem etale_affine_hasUniversallyBoundedFibers
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [Etale g] :
    HasUniversallyBoundedFibers g := by
  have : LocallyQuasiFinite g := ⟨fun {U} hU {V} hV e ↦ by
    let φ := g.appLE U V e
    algebraize [φ.hom]
    have : Algebra.Etale _ _ := (g.etale_appLE hU hV e).toAlgebra
    have : Algebra.EssFiniteType Γ(Z, U) Γ(Y, V) := .of_finiteType _ _
    change Algebra.QuasiFinite _ _
    infer_instance⟩
  exact hasUniversallyBoundedFibers_of_locallyQuasiFinite g

/-- The fibre degrees of an étale morphism from an affine scheme are bounded. -/
private theorem etale_affine_exists_nat_bound
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [Etale g] :
    ∃ n : ℕ, BoundsFiberDegrees g (n : ℤ) := by
  obtain ⟨N, hN⟩ := etale_affine_hasUniversallyBoundedFibers g
  refine ⟨N.toNat, fun z ↦ ?_⟩
  obtain ⟨r, hr, hrank⟩ := hN z
  exact ⟨r, hr.trans N.self_le_toNat, hrank⟩

/-- If the fibre degrees of an étale morphism are at most `n`, then every fibre over the spectrum of
a field has at most `n` points. -/
theorem etale_boundsFiberDegrees_fieldFibers
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Etale g] (n : ℕ)
    (h : BoundsFiberDegrees g (n : ℤ)) :
    ∀ (K : Type u) [Field K] (z : Spec (.of K) ⟶ Z),
      Cardinal.mk (Limits.pullback z g : Scheme.{u}) ≤ n :=
  ((etale_boundsFiberDegrees_tfae g n).out 1 2).mp h

/-- An étale morphism whose fibre degrees are at most `0` has empty source. -/
theorem etale_bounds_zero_source_isEmpty
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Etale g]
    (h : BoundsFiberDegrees g (0 : ℤ)) : IsEmpty Y := by
  classical
  refine ⟨fun y ↦ ?_⟩
  let K := Y.residueField y
  let z : Spec (.of K) ⟶ Z := Y.fromSpecResidueField y ≫ g
  have hcard := etale_boundsFiberDegrees_fieldFibers g 0 h K z
  have hne : Nonempty (Limits.pullback z g : Scheme.{u}) := by
    let φ : Spec (.of K) ⟶ (Limits.pullback z g : Scheme.{u}) :=
      Limits.pullback.lift (𝟙 _) (Y.fromSpecResidueField y) (by simp [z])
    exact ⟨φ (IsLocalRing.closedPoint K)⟩
  exact not_le_of_gt (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)) hcard

/-- The image of the diagonal of an étale morphism with affine source is open and closed. -/
private theorem etale_diagonal_range_isClopen
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [Etale g] :
    IsClopen (Set.range (Limits.pullback.diagonal g).base) := by
  have : Unramified g := unramified_of_etale g
  have : IsOpenImmersion (Limits.pullback.diagonal g) :=
    Unramified.isOpenImmersion_diagonal g
  constructor
  · exact (inferInstance : IsClosedImmersion (Limits.pullback.diagonal g))
      |>.isClosedEmbedding.isClosed_range
  · exact IsOpenImmersion.isOpen_range (Limits.pullback.diagonal g)

/-- The complement of an open and closed image in an affine scheme is an affine open subscheme. -/
private theorem clopen_range_complement_isAffine
    {S T : Scheme.{u}} [IsAffine T] (d : S ⟶ T)
    (hd : IsClopen (Set.range d.base)) :
    ∃ U : T.Opens, (U : Set T) = (Set.range d.base)ᶜ ∧ IsAffine U.toScheme := by
  let U : T.Opens := ⟨(Set.range d.base)ᶜ, hd.1.isOpen_compl⟩
  refine ⟨U, rfl, ?_⟩
  have : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion U.ι (by simpa [U] using hd.2.isClosed_compl)
  exact AlgebraicGeometry.isAffine_of_isAffineHom U.ι

/-- The complement of the diagonal of an étale morphism of affine schemes is an affine open
subscheme of the fibre product. -/
private theorem etale_diagonal_complement_isAffine
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [IsAffine Z] [Etale g] :
    ∃ U : (Limits.pullback.diagonalObj (C := Scheme) g).Opens,
      U.1 =
        (Set.range (Limits.pullback.diagonal g).base)ᶜ ∧ IsAffine U.toScheme :=
  clopen_range_complement_isAffine (Limits.pullback.diagonal g) (etale_diagonal_range_isClopen g)

/-- A set that injects into the complement of a point of a set with at most `n` elements has at most
`n - 1` elements. -/
private theorem mk_le_sub_one_of_injective {α β : Type u} {j : β → α} (hj : Function.Injective j)
    {x₀ : α} (hne : ∀ x, j x ≠ x₀) {n : ℕ} (h : Cardinal.mk α ≤ n) :
    Cardinal.mk β ≤ (n - 1 : ℕ) := by
  have hinj : Function.Injective (fun o : Option β ↦ o.elim x₀ j) := by
    rintro (_ | x) (_ | y) hxy
    · rfl
    · exact (hne y hxy.symm).elim
    · exact (hne x hxy).elim
    · exact congrArg some (hj hxy)
  have hle : Cardinal.mk β + 1 ≤ n := Cardinal.mk_option.symm.trans_le
    ((Cardinal.mk_le_of_injective hinj).trans h)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp
    ((self_le_add_right _ 1).trans_lt (hle.trans_lt Cardinal.natCast_lt_aleph0))
  rw [hm] at hle ⊢
  norm_cast at hle ⊢
  lia

/-- Let `g : Y ⟶ Z` be an étale morphism of affine schemes with fibre degrees at most `n`. The
complement of the diagonal in `Y ×[Z] Y` is affine, and its second projection to `Y` has fibre
degrees at most `n - 1`. -/
private theorem etale_diagonal_complement_bounds
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [IsAffine Z] [Etale g]
    (n : ℕ) (h : BoundsFiberDegrees g (n : ℤ)) :
    ∃ U : (Limits.pullback.diagonalObj g).Opens,
      U.1 = (Set.range (Limits.pullback.diagonal g).base)ᶜ ∧ IsAffine U.toScheme ∧
      BoundsFiberDegrees (U.ι ≫ Limits.pullback.snd g g) ((n - 1 : ℕ) : ℤ) := by
  obtain ⟨U, hU, hUA⟩ := etale_diagonal_complement_isAffine g
  let p := Limits.pullback.snd g g
  have hp : BoundsFiberDegrees p (n : ℤ) :=
    (boundsFiberDegrees_isStableUnderBaseChange (n : ℤ)).of_isPullback
      (IsPullback.of_hasPullback g g) h
  refine ⟨U, hU, hUA, (etale_boundsFiberDegrees_tfae (U.ι ≫ p) (n - 1)).out 2 1 |>.mp ?_⟩
  intro K _ z
  let j := (pullbackLeftPullbackSndIso z p U.ι).inv ≫
    Limits.pullback.fst (Limits.pullback.snd z p) U.ι
  have hj : j ≫ Limits.pullback.snd z p = Limits.pullback.snd z (U.ι ≫ p) ≫ U.ι := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
      pullbackLeftPullbackSndIso_inv_snd_snd]
  let t := IsLocalRing.closedPoint K
  let a := Limits.pullback.lift (𝟙 _) (z ≫ Limits.pullback.diagonal g)
    (show 𝟙 _ ≫ z = (z ≫ Limits.pullback.diagonal g) ≫ p by simp [p])
  have ha : a ≫ Limits.pullback.snd z p = z ≫ Limits.pullback.diagonal g :=
    Limits.pullback.lift_snd _ _ _
  refine mk_le_sub_one_of_injective (j := j) (x₀ := a t) j.isOpenEmbedding.injective
    (fun x hx ↦ ?_) (etale_boundsFiberDegrees_fieldFibers p n hp K z)
  have hxU : U.ι (Limits.pullback.snd z (U.ι ≫ p) x) ∈ (Set.range (Limits.pullback.diagonal g))ᶜ :=
    hU ▸ (Limits.pullback.snd z (U.ι ≫ p) x).2
  refine hxU ⟨z t, ?_⟩
  have h : (z ≫ Limits.pullback.diagonal g) t = (Limits.pullback.snd z (U.ι ≫ p) ≫ U.ι) x := by
    rw [← ha, ← hj]
    exact congrArg (Limits.pullback.snd z p) hx.symm
  exact h

/-- An étale morphism of affine schemes with fibre degrees at most `1` is universally injective. -/
private theorem etale_affine_universallyInjective_of_bound_one
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsAffine Y] [IsAffine Z] [Etale g]
    (h : BoundsFiberDegrees g (1 : ℤ)) : UniversallyInjective g := by
  obtain ⟨U, hU, hUA, hq⟩ := etale_diagonal_complement_bounds g 1 (by simpa using h)
  have hEmpty : IsEmpty U.toScheme := etale_bounds_zero_source_isEmpty _ (by simpa using hq)
  refine (UniversallyInjective.iff_diagonal g).2 ⟨fun x ↦ ?_⟩
  by_contra hx
  have hxU : x ∈ U.1 := by
    rw [hU]
    simpa using hx
  exact hEmpty.false ⟨x, hxU⟩

/-- Let `P` be étale local on the target. A morphism has `P` if its base change along a surjective
étale morphism has `P`. -/
private theorem of_baseChange_along_surjective_etale
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Etale g] [Surjective g]
    (h : P (Limits.pullback.snd f g)) : P f := by
  classical
  let 𝒰 : Z.Cover Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers Z (fun _ : Z ↦ Y) (fun _ ↦ g)
      (fun z ↦ by
        obtain ⟨y, hy⟩ := g.surjective z
        exact ⟨z, y, hy⟩)
      (fun _ ↦ inferInstance)
  exact (‹P.IsLocalAtTarget Scheme.etalePrecoverage›).of_zeroHypercover
    (f := f) 𝒰 (fun _ ↦ h)

/-- A property that is étale local on the source holds for every morphism from the empty scheme. -/
private theorem property_of_empty_source
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty X] : P f := by
  let 𝒰 : X.Cover Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers (Empty : Type) (fun i ↦ isEmptyElim i)
      (fun i ↦ isEmptyElim i) (fun x ↦ isEmptyElim x)
      (fun i ↦ isEmptyElim i)
  have hindex : IsEmpty 𝒰.I₀ := by
    dsimp [𝒰, Scheme.Cover.mkOfCovers]
    infer_instance
  exact (‹P.IsLocalAtSource Scheme.etalePrecoverage›).of_zeroHypercover
    (f := f) 𝒰 (fun i ↦ False.elim (hindex.false i))

/-- A Zariski covering is an étale covering. -/
private def etaleCoverOfZariskiCover {T : Scheme.{u}}
    (𝒰 : T.Cover Scheme.zariskiPrecoverage) :
    T.Cover Scheme.etalePrecoverage :=
  𝒰.changeProp (fun i ↦ by infer_instance)

/-- A property invariant under isomorphisms passes from `g` to `f` if `e.hom ≫ f = g`. -/
private theorem property_of_iso_hom_comp_eq
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {A B C : Scheme.{u}} (e : A ≅ B) (f : B ⟶ C) (g : A ⟶ C) (h : e.hom ≫ f = g) (hg : P g) :
    P f :=
  (MorphismProperty.cancel_left_of_respectsIso P e.hom f).mp (h ▸ hg)

/-- An étale morphism is a surjective étale morphism followed by the inclusion of an open
subscheme. -/
private theorem exists_surjective_etale_comp_ι_eq
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Etale g] :
    ∃ (O : Z.Opens) (gO : Y ⟶ O.toScheme), Etale gO ∧ Surjective gO ∧ gO ≫ O.ι = g := by
  let O : Z.Opens := ⟨Set.range g.base, g.isOpenMap.isOpen_range⟩
  have hgRange : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ O := fun y _ ↦ ⟨y, rfl⟩
  have hgOι : (Y.topIso.inv ≫ g.resLE O ⊤ hgRange) ≫ O.ι = g := by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.toIso_inv_ι,
      Category.id_comp]
  refine ⟨O, _, ?_, ⟨fun z ↦ ?_⟩, hgOι⟩
  · have : Etale (g.resLE O ⊤ hgRange) := inferInstance
    infer_instance
  · obtain ⟨y, hy⟩ := z.2
    exact ⟨y, Subtype.ext ((congrArg (fun a : Y ⟶ Z ↦ a y) hgOι).trans hy)⟩

/-- If `P` is étale local on the source, it can be checked on a Zariski covering of the source. -/
private theorem property_of_zariskiCover_source
    (P : MorphismProperty Scheme.{u}) [P.IsLocalAtSource Scheme.etalePrecoverage]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : X.Cover Scheme.zariskiPrecoverage)
    (h : ∀ i, P (𝒰.f i ≫ f)) : P f :=
  (‹P.IsLocalAtSource Scheme.etalePrecoverage›).of_zeroHypercover (f := f)
    (etaleCoverOfZariskiCover 𝒰) h

/-- Let `g` be étale. Then `f ≫ g` has `P` if its base change along `g` has `P`. -/
private theorem comp_of_pullbackSnd
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale g]
    (h : P (Limits.pullback.snd (f ≫ g) g)) : P (f ≫ g) := by
  obtain ⟨O, gO, _, _, hg⟩ := exists_surjective_etale_comp_ι_eq g
  have hf : (f ≫ gO) ≫ O.ι = f ≫ g := by rw [Category.assoc, hg]
  have hO : P (Limits.pullback.snd (f ≫ gO) gO) := by
    have hp : IsPullback (Limits.pullback.fst (f ≫ gO) gO) (Limits.pullback.snd (f ≫ gO) gO)
        (f ≫ g) g :=
      hf ▸ hg ▸ IsPullback.of_isLimit (pullbackIsPullbackOfCompMono (f ≫ gO) gO O.ι)
    exact property_of_iso_hom_comp_eq P (hp.isoIsPullback _ _ (.of_hasPullback (f ≫ g) g)).symm
      _ _ (by simp) h
  rw [← hf]
  exact ‹P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})›.postcomp O.ι
    inferInstance _ (of_baseChange_along_surjective_etale P _ gO hO)

/-- The diagonal of an étale morphism and the complement of its image cover the fibre product. -/
private noncomputable def diagonalCover {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Etale g]
    (U : (Limits.pullback g g : Scheme.{u}).Opens)
    (hU : U.1 = (Set.range (Limits.pullback.diagonal g).base)ᶜ) :
    (Limits.pullback g g : Scheme.{u}).Cover Scheme.zariskiPrecoverage :=
  Scheme.Cover.mkOfCovers Bool
    (fun b ↦ match b with | false => Y | true => U.toScheme)
    (fun b ↦ match b with | false => Limits.pullback.diagonal g | true => U.ι)
    (fun t ↦ by
      by_cases ht : t ∈ Set.range (Limits.pullback.diagonal g).base
      · obtain ⟨y, hy⟩ := ht
        exact ⟨false, y, hy⟩
      · exact ⟨true, ⟨t, (hU ▸ ht : t ∈ U.1)⟩, rfl⟩)
    (fun b ↦ by
      have : Unramified g := unramified_of_etale g
      cases b
      · exact Unramified.isOpenImmersion_diagonal g
      · exact (inferInstance : IsOpenImmersion U.ι))

/-- Let `f` have `P` and let `g` be étale. The projection from the base change of `f` to the second
factor of `Y ×[Z] Y` has `P` if it does so outside the diagonal. -/
private theorem pullbackSnd_comp_snd_of_compl_diagonal
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage] [P.IsLocalAtTarget Scheme.etalePrecoverage]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z) [Etale g]
    (U : (Limits.pullback g g : Scheme.{u}).Opens)
    (hU : U.1 = (Set.range (Limits.pullback.diagonal g).base)ᶜ)
    (h : P (Limits.pullback.snd (Limits.pullback.snd f (Limits.pullback.fst g g)) U.ι ≫
      U.ι ≫ Limits.pullback.snd g g)) :
    P (Limits.pullback.snd f (Limits.pullback.fst g g) ≫ Limits.pullback.snd g g) := by
  let d := Limits.pullback.diagonal g
  let p₁ := Limits.pullback.fst g g
  let k := Limits.pullback.snd f p₁
  refine property_of_zariskiCover_source P _ ((diagonalCover g U hU).pullback₁ k) fun b ↦ ?_
  cases b
  · have : Etale (d ≫ p₁) := by simp only [d, p₁, Limits.pullback.diagonal_fst]; infer_instance
    have he : P ((pullbackLeftPullbackSndIso f p₁ d).hom ≫ Limits.pullback.snd f (d ≫ p₁)) :=
      precomp_of_etale P _ _ inferInstance (pullbackSnd_of_etale P f (d ≫ p₁) hf inferInstance)
    rw [pullbackLeftPullbackSndIso_hom_snd] at he
    have e : Limits.pullback.snd k d =
        Limits.pullback.fst k d ≫ k ≫ Limits.pullback.snd g g := by
      rw [Limits.pullback.condition_assoc, Limits.pullback.diagonal_snd, Category.comp_id]
    exact (congrArg (fun k ↦ P k) e).mp he
  · exact (congrArg (fun k ↦ P k) (Limits.pullback.condition_assoc (Limits.pullback.snd g g))).mpr h

/-- Let `P` be étale local on the source and on the target and preserved by postcomposition with
open immersions. For affine schemes and `g` étale with bounded fibre degrees, if `f` has `P`, then
so does `f ≫ g`. -/
private theorem postcomp_etale_affine_bound
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z) [Etale g]
    (n : ℕ) (hn : BoundsFiberDegrees g (n : ℤ)) : P (f ≫ g) := by
  induction n using Nat.strong_induction_on generalizing X Y Z f g with
  | h n ih =>
    obtain rfl | rfl | hn2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by lia
    · have hEmpty : IsEmpty Y := etale_bounds_zero_source_isEmpty g (by simpa using hn)
      have : IsEmpty X := ⟨fun x ↦ hEmpty.false (f x)⟩
      exact property_of_empty_source P (f ≫ g)
    · have : UniversallyInjective g :=
        etale_affine_universallyInjective_of_bound_one g (by simpa using hn)
      exact postcomp_universallyInjective_etale P f hf g
    obtain ⟨U, hU, hUA, hq⟩ := etale_diagonal_complement_bounds g n hn
    have hk := pullbackSnd_of_etale P f (Limits.pullback.fst g g) hf inferInstance
    refine comp_of_pullbackSnd P f g (property_of_iso_hom_comp_eq P _ _ _
      (pullbackRightPullbackFstIso_hom_snd g g f)
      (pullbackSnd_comp_snd_of_compl_diagonal P f hf g U hU ?_))
    exact ih (n - 1) (by lia) _ (pullbackSnd_of_etale P _ U.ι hk inferInstance) _ hq

/-- The case of affine `Y` and `Z` of `postcomp_etale_general`. -/
private theorem postcomp_etale_of_isAffine
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z) [Etale g] : P (f ≫ g) := by
  obtain ⟨n, hn⟩ := etale_affine_exists_nat_bound g
  refine property_of_zariskiCover_source P _ X.affineCover fun i ↦ ?_
  have : IsAffine (X.affineCover.X i) := Scheme.isAffine_affineCover X i
  rw [← Category.assoc]
  exact postcomp_etale_affine_bound P _ (precomp_of_etale P _ f inferInstance hf) g n hn

/-- The case of affine `Z` of `postcomp_etale_general`. -/
private theorem postcomp_etale_of_isAffine_target
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} [IsAffine Z] (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z) [Etale g] :
    P (f ≫ g) := by
  refine property_of_zariskiCover_source P _ (Y.affineCover.pullback₁ f) fun j ↦ ?_
  have : IsAffine (Y.affineCover.X j) := Scheme.isAffine_affineCover Y j
  have : IsOpenImmersion (Y.affineCover.f j) := Y.affineCover.map_prop j
  refine (congrArg (fun k ↦ P k) (Limits.pullback.condition_assoc (f := f)
    (g := Y.affineCover.f j) g)).mpr ?_
  exact postcomp_etale_of_isAffine P _ (pullbackSnd_of_etale P f _ hf inferInstance) _

/-- Let `P` be étale local on the source and on the target and preserved by postcomposition with
open immersions. If `f` has `P` and `g` is étale, then `f ≫ g` has `P`. -/
private theorem postcomp_etale_general
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (hf : P f) (g : Y ⟶ Z) [Etale g] :
    P (f ≫ g) := by
  refine (‹P.IsLocalAtTarget Scheme.etalePrecoverage›).of_zeroHypercover (f := f ≫ g)
    (etaleCoverOfZariskiCover Z.affineCover) fun i ↦ ?_
  have : IsAffine (Z.affineCover.X i) := Scheme.isAffine_affineCover Z i
  have : IsOpenImmersion (Z.affineCover.f i) := Z.affineCover.map_prop i
  have hsnd {T : Scheme.{u}} (t : T ⟶ Z) : Etale (Limits.pullback.snd g t) := inferInstance
  exact property_of_iso_hom_comp_eq P _ _ _
    (pullbackRightPullbackFstIso_hom_snd g (Z.affineCover.f i) f)
    (have := hsnd (Z.affineCover.f i)
    postcomp_etale_of_isAffine_target P _ (pullbackSnd_of_etale P f _ hf inferInstance)
      (Limits.pullback.snd g (Z.affineCover.f i)))

/-- A property of morphisms of schemes that is étale local on the source, étale local on the target
and preserved by postcomposition with open immersions is étale local on source and target. -/
@[stacks 04R2]
theorem isEtaleLocalOnSourceAndTarget_of_isLocalAtSource_isLocalAtTarget
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})] :
    IsEtaleLocalOnSourceAndTarget P :=
  { precomp := ⟨fun {X Y Z} a ha f hf ↦ precomp_of_etale P a f ha hf⟩
    pullbackSnd_of_etale := fun f hf g hg ↦
      AlgebraicGeometry.pullbackSnd_of_etale P f g hf hg
    iff_forall_exists_etale_neighborhood := by
      intro X Y f
      constructor
      · intro hf x
        exact ⟨X, Y, 𝟙 X, 𝟙 Y, f, x, inferInstance, inferInstance, by simp,
          by simp, hf⟩
      · intro h
        classical
        choose U V a b k u ha hb hu hcomm hP using h
        let 𝒰 : X.Cover Scheme.etalePrecoverage :=
          Scheme.Cover.mkOfCovers X U a (fun x ↦ ⟨x, u x, hu x⟩) ha
        exact (‹P.IsLocalAtSource Scheme.etalePrecoverage›).of_zeroHypercover
          (f := f) 𝒰 (fun x ↦ by
            have hk : P (k x) := hP x
            have : Etale (b x) := hb x
            have hkb : P (k x ≫ b x) := postcomp_etale_general P (k x) hk (b x)
            change P (a x ≫ f)
            rw [← hcomm x]
            exact hkb) }

end AlgebraicGeometry
