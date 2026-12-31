/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyReducedGenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.FieldTheory.PrimeField
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.DenseFlatLocus
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldSpecMap
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueFieldOfSpec
public import SchemeTheory.MoreOnMorphisms.GenericFibre.IntegralModel
public import SchemeTheory.MoreOnMorphisms.GenericFibreReduction
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.Schemes.ReductionMap
public import SchemeTheory.Varieties.Geometric.ReducedReduction

/-!
# Making the generic fibre geometrically reduced

A finite type morphism to an irreducible scheme becomes flat and of finite presentation with
geometrically reduced generic fibre after restricting to a nonempty open subset of the base, making
a finite universally homeomorphic base change from an integral affine scheme, and reducing the total
space.

## Main results

* `AlgebraicGeometry.exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber`: the
  open restriction together with the finite universally homeomorphic diagram.

## References

* [Stacks Project, Lemma 37.24.7 (Tag 0550)](https://stacks.math.columbia.edu/tag/0550)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-! ### Finite subalgebras of a purely inseparable extension -/

/-- If `b ^ N` lies in the field of fractions `K` of `R`, then `(d b) ^ N` lies in `R` for some
nonzero `d` in `R`. -/
private theorem exists_mul_pow_mem_range {R K L : Type*} [CommRing R] [IsDomain R] [Field K]
    [Field L] [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsFractionRing R K]
    {b : L} {N : ℕ} (hN : N ≠ 0) (hb : b ^ N ∈ (algebraMap K L).range) :
    ∃ d : R, algebraMap R L d ≠ 0 ∧ (algebraMap R L d * b) ^ N ∈ (algebraMap R L).range := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hd' : algebraMap R L d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (map_ne_zero _).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)
  refine ⟨d, hd', d ^ N * a, ?_⟩
  rw [mul_pow, ← hc, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    map_mul, map_pow, pow_succ, mul_assoc, mul_div_cancel₀ _ hd']

/-- A finite purely inseparable extension `L` of the field of fractions `K` of a domain `R` is
generated over `K` by finitely many elements `z` for which there are a prime number `p` and an `n >
0` such that `z ^ p ^ n` and `p ^ n z` lie in `R`. -/
private theorem exists_finite_adjoin_eq_top_pow_mem_range (R K L : Type*) [CommRing R] [IsDomain R]
    [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsFractionRing R K] [Module.Finite K L] [IsPurelyInseparable K L] :
    ∃ (p : ℕ) (Z : Set L), p.Prime ∧ Z.Finite ∧ IntermediateField.adjoin K Z = ⊤ ∧
      ∀ z ∈ Z, ∃ n > 0, z ^ p ^ n ∈ (algebraMap R L).range ∧
        p ^ n • z ∈ (algebraMap R L).range := by
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain hp0 | rfl := CharP.char_is_prime_or_zero K p
  · have : Fact p.Prime := ⟨hp0⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have key (b : L) : ∃ n > 0, ∃ d : R, algebraMap R L d ≠ 0 ∧
        (algebraMap R L d * b) ^ p ^ n ∈ (algebraMap R L).range := by
      obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem K p b
      refine ⟨n + 1, n.succ_pos, exists_mul_pow_mem_range (K := K) (pow_ne_zero _ hp0.ne_zero) ?_⟩
      rw [pow_succ, pow_mul]
      exact pow_mem hn p
    choose n hn d hd hpow using key
    obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra K L).FG)
    refine ⟨p, (fun b ↦ algebraMap R L (d b) * b) '' s, hp0, s.finite_toSet.image _, ?_, ?_⟩
    · rw [← top_le_iff, ← IntermediateField.adjoin_eq_top_of_algebra K _ hs,
        IntermediateField.adjoin_le_iff]
      intro b hb
      rw [← mul_div_cancel_left₀ b (hd b)]
      refine div_mem (IntermediateField.subset_adjoin K _ ⟨b, hb, rfl⟩) ?_
      rw [IsScalarTower.algebraMap_apply R K L]
      exact IntermediateField.algebraMap_mem _ _
    · rintro - ⟨b, -, rfl⟩
      refine ⟨n b, hn b, hpow b, 0, ?_⟩
      rw [map_zero, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (hn b).ne', zero_mul]
  · have : CharZero K := CharP.charP_to_charZero K
    refine ⟨2, ∅, Nat.prime_two, Set.finite_empty, ?_, by simp⟩
    rw [IntermediateField.adjoin_empty, ← top_le_iff]
    intro x _
    obtain ⟨y, hy⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K L x
    exact IntermediateField.mem_bot.2 ⟨y, hy⟩

/-- The residue field extensions of `Spec S ⟶ Spec R` are purely inseparable if those of the ring
homomorphism `R ⟶ S` are. -/
private theorem isPurelyInseparable_residueFieldMap_specMap
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : ∀ (𝔭 : Ideal R) [𝔭.IsPrime] (𝔮 : Ideal S) [𝔮.IsPrime] (h : 𝔭 = 𝔮.comap (algebraMap R S)),
      (Ideal.ResidueField.map 𝔭 𝔮 (algebraMap R S) h).IsPurelyInseparable)
    (z : Spec (.of S)) :
    RingHom.IsPurelyInseparable
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).residueFieldMap z).hom := by
  let f := CommRingCat.ofHom (algebraMap R S)
  have := z.isPrime
  have := (Spec.map f z).isPrime
  have hi {A B : CommRingCat.{u}} (e : A ≅ B) : e.hom.hom.IsPurelyInseparable :=
    RingHom.isPurelyInseparable_of_surjective _ (ConcreteCategory.bijective_of_isIso e.hom).2
  rw [residueFieldMap_specMap f z]
  exact ((hi (Scheme.Spec.residueFieldIso (.of R) (Spec.map f z))).comp
    (h (Spec.map f z).asIdeal z.asIdeal rfl)).comp (hi (Scheme.Spec.residueFieldIso (.of S) z).symm)

/-- Let `p` be a prime number and let `S` be a finite `R`-algebra containing `R` and generated by
elements `x` such that `x ^ p ^ n` and `p ^ n x` lie in `R` for some `n > 0`. Then `Spec S ⟶ Spec R`
is a universal homeomorphism. -/
private theorem universalHomeomorphism_specMap_of_adjoin_pow_eq_top
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] {p : ℕ}
    (hp : p.Prime) (hinj : Function.Injective (algebraMap R S))
    (hgen : Algebra.adjoin R {x : S | ∃ n > 0,
      x ^ p ^ n ∈ (algebraMap R S).range ∧ p ^ n • x ∈ (algebraMap R S).range} = ⊤) :
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  open _root_.PrimeSpectrum in
  obtain ⟨hhom, hres, -⟩ :=
    isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_pow_eq_top.{u, u, u, u}
      p hp ((RingHom.injective_iff_ker_eq_bot _).1 hinj ▸ bot_le) hgen
  refine (universalHomeomorphism_iff_integral_universallyInjective_surjective _).2
    ⟨IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance), ?_,
      ⟨hhom.bijective.2⟩⟩
  apply ((tfae_universallyInjective
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))).out 1 3).2
  exact ⟨hhom.bijective.1,
    isPurelyInseparable_residueFieldMap_specMap fun 𝔭 _ 𝔮 _ h ↦
      (hres 𝔭 𝔮 h).elim (RingHom.isPurelyInseparable_of_surjective _) And.right⟩

/-- Let `L` be a finite purely inseparable extension of the field of fractions of a domain `R`.
There is a finite `R`-subalgebra `S` of `L` with field of fractions `L` such that `Spec S ⟶ Spec R`
is a universal homeomorphism. -/
private theorem exists_subalgebra_finite_universalHomeomorphism (R K L : Type u) [CommRing R]
    [IsDomain R] [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsFractionRing R K] [Module.Finite K L] [IsPurelyInseparable K L] :
    ∃ S : Subalgebra R L, Module.Finite R S ∧ IsFractionRing S L ∧
      UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  obtain ⟨p, Z, hp, hZfin, hZtop, hZ⟩ := exists_finite_adjoin_eq_top_pow_mem_range R K L
  let S : Subalgebra R L := Algebra.adjoin R Z
  have hfin : Module.Finite R S := Algebra.finite_adjoin_of_finite_of_isIntegral hZfin fun x hx ↦ by
    obtain ⟨n, -, ⟨r, hr⟩, -⟩ := hZ x hx
    exact .of_pow (pow_pos hp.pos n) (hr ▸ isIntegral_algebraMap)
  have hinj : Function.Injective (algebraMap R S) := fun x y h ↦ by
    refine IsFractionRing.injective R K ((algebraMap K L).injective ?_)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg Subtype.val h
  have : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective S L).2 Subtype.val_injective
  refine ⟨S, hfin, .of_adjoin_eq_top_of_isFractionRing (A := R) (K := K)
    (Subtype.val : Z → L) (Subtype.range_coe.symm ▸ hZtop) (fun a ↦ ⟨algebraMap R S a, ?_⟩)
      (Set.range_subset_iff.2 fun z ↦ ⟨(⟨z, Algebra.subset_adjoin z.2⟩ : S), rfl⟩),
    universalHomeomorphism_specMap_of_adjoin_pow_eq_top hp hinj (top_unique ?_)⟩
  · exact IsScalarTower.algebraMap_apply R K L a
  · rw [← Algebra.adjoin_adjoin_coe_preimage (R := R) (s := Z)]
    refine Algebra.adjoin_mono fun x hx ↦ ?_
    obtain ⟨n, hn, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := hZ x hx
    exact ⟨n, hn, ⟨r, Subtype.ext hr⟩, ⟨r', Subtype.ext hr'⟩⟩

/-! ### Reductions and base change -/

/-- The nilradical of a scheme restricts to the nilradical of an open subscheme. -/
private theorem nilradical_comap_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : Y.nilradical.comap f = X.nilradical := by
  have : IsReduced Y.nilradical.subscheme := isReduced_nilradical_subscheme Y
  have : IsReduced (pullback f Y.nilradical.subschemeι) :=
    isReduced_of_isOpenImmersion (pullback.snd f Y.nilradical.subschemeι)
  refine ker_eq_nilradical_of_support_eq_top (pullback.fst f Y.nilradical.subschemeι)
    (SetLike.coe_injective ?_)
  rw [Scheme.Hom.support_ker, Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι,
    Scheme.support_nilradical]
  simp

/-- If the nilradical of `Y` generates the nilradical of `X`, the reduction of `X` is the base
change of the reduction of `Y`. -/
private theorem exists_isPullback_nilradical_subschemeι {X Y : Scheme.{u}} (h : X ⟶ Y)
    (hnil : Y.nilradical.comap h = X.nilradical) :
    ∃ a, IsPullback a X.nilradical.subschemeι Y.nilradical.subschemeι h := by
  rw [← hnil]
  let e := Y.nilradical.comapIso h
  refine ⟨e.hom ≫ pullback.snd _ _, (IsPullback.of_iso_pullback ⟨?_⟩ e
    (Scheme.IdealSheafData.comapIso_hom_fst _ _) rfl).flip⟩
  rw [← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc, pullback.condition]

/-- The reduction of `X ×_Z U`, for an open subscheme `U` of `Y`, is the restriction to `U` of the
reduction of `X ×_Z Y`. -/
private theorem exists_isPullback_reduction_fst {X Y Z U : Scheme.{u}} (f : X ⟶ Z) (q : Y ⟶ Z)
    (j : U ⟶ Y) [IsOpenImmersion j] {q' : U ⟶ Z} (hq : q' = j ≫ q) :
    ∃ a, IsPullback a ((pullback q' f).nilradical.subschemeι ≫ pullback.fst q' f)
      ((pullback q f).nilradical.subschemeι ≫ pullback.fst q f) j := by
  subst hq
  obtain ⟨c, h⟩ : ∃ c, IsPullback c (pullback.fst (j ≫ q) f) (pullback.fst q f) j :=
    ⟨_, IsPullback.of_right' (IsPullback.of_hasPullback (j ≫ q) f).flip
      (IsPullback.of_hasPullback q f).flip⟩
  have : IsOpenImmersion c := MorphismProperty.of_isPullback h.flip ‹IsOpenImmersion j›
  obtain ⟨a, ha⟩ :=
    exists_isPullback_nilradical_subschemeι c (nilradical_comap_of_isOpenImmersion c)
  exact ⟨a, ha.paste_vert h⟩

/-- For a domain `R` with field of fractions `L`, the generic point `Spec κ(η) ⟶ Spec R` is
isomorphic to `Spec L ⟶ Spec R`. -/
private theorem exists_specResidueField_genericPoint_iso (R L : Type u) [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] :
    ∃ e : Spec ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) ≅ Spec (.of L),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R L)) =
        (Spec (.of R)).fromSpecResidueField (genericPoint (Spec (.of R))) := by
  let η := genericPoint (Spec (.of R))
  let : Algebra R ((Spec (.of R)).residueField η) := specResidueFieldAlgebra (.of R) η
  have : IsFractionRing R ((Spec (.of R)).residueField η) :=
    isFractionRing_specResidueField_genericPoint (.of R)
  let a : L ≃ₐ[R] (Spec (.of R)).residueField η := IsLocalization.algEquiv (nonZeroDivisors R) _ _
  refine ⟨Scheme.Spec.mapIso (a.toRingEquiv.toCommRingCatIso
    (S := (Spec (.of R)).residueField η)).op, ?_⟩
  change Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← Category.comp_id ((Spec (.of R)).fromSpecResidueField η),
    ← specMap_ΓSpecIso_inv_appTop_Γevaluation]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ (a.commutes r).trans ?_))
  have h : Scheme.Hom.appTop (𝟙 (Spec (.of R))) ≫ (Spec (.of R)).Γevaluation η =
      (Spec (.of R)).Γevaluation η := by rw [Scheme.Hom.id_appTop, Category.id_comp]
  exact (congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso (.of R)).inv r)) h).symm

/-- Let `R` be a domain with field of fractions `L` and let `f : X ⟶ Spec R` be a morphism. If the
reduction of the base change of `X` to `L` is geometrically reduced over `L`, then the generic fibre
of the reduction of `X` is geometrically reduced. -/
private theorem geometricallyReduced_fiber_reduction {X Z : Scheme.{u}} (R L : Type u) [CommRing R]
    [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L] {f : X ⟶ Spec (.of R)} {a : Z ⟶ X}
    {b : Z ⟶ Spec (.of L)} (h : IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap R L))))
    (hb : GeometricallyReduced (Z.nilradical.subschemeι ≫ b)) (η : Spec (.of R))
    (hη : IsGenericPoint η Set.univ) :
    GeometricallyReduced ((X.nilradical.subschemeι ≫ f).fiberToSpecResidueField η) := by
  have : MorphismProperty.RespectsIso @GeometricallyReduced.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hη' : genericPoint (Spec (.of R)) = η := (genericPoint_spec _).eq hη
  obtain ⟨e, he⟩ := hη' ▸ exists_specResidueField_genericPoint_iso R L
  have hZ : IsPullback a (b ≫ e.inv) f ((Spec (.of R)).fromSpecResidueField η) :=
    h.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa using (Iso.eq_inv_comp e).2 he)
  obtain ⟨c, hc⟩ := exists_isPullback_nilradical_subschemeι (f.fiberι η)
    (comap_nilradical_fiberι f η (by simp [genericPoints_eq_singleton, hη']))
  have hF := hc.paste_vert (isPullback_fiberι_fiberToSpecResidueField f η)
  let i : Z ≅ f.fiber η := hZ.isoPullback
  refine (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced hF.isoPullback.hom
    ((X.nilradical.subschemeι ≫ f).fiberToSpecResidueField η)).1 ?_
  rw [show hF.isoPullback.hom ≫ (X.nilradical.subschemeι ≫ f).fiberToSpecResidueField η =
    (f.fiber η).nilradical.subschemeι ≫ f.fiberToSpecResidueField η from hF.isoPullback_hom_snd]
  refine (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced (reductionIso i).hom
    _).1 ?_
  have hi : i.hom ≫ f.fiberToSpecResidueField η = b ≫ e.inv := hZ.isoPullback_hom_snd
  rw [← Category.assoc, reductionIso_hom_comp_subschemeι, Category.assoc, hi, ← Category.assoc]
  exact (MorphismProperty.cancel_right_of_respectsIso @GeometricallyReduced _ e.inv).2 hb

/-- Restriction to an open subscheme of the base preserves geometrically reduced generic fibres. -/
private theorem geometricallyReduced_genericFiber_of_isPullback_openImmersion
    {Z X U Y : Scheme.{u}} [IsIntegral Y] [IsIntegral U] {a : Z ⟶ X} {g : Z ⟶ U}
    {f : X ⟶ Y} {j : U ⟶ Y} [IsOpenImmersion j] (h : IsPullback a g f j)
    (hgeo : ∀ η : Y, IsGenericPoint η Set.univ →
      GeometricallyReduced (f.fiberToSpecResidueField η)) (η : U) (hη : IsGenericPoint η Set.univ) :
    GeometricallyReduced (g.fiberToSpecResidueField η) := by
  refine MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback h η)
    (hgeo (j η) ?_)
  rw [hη.eq (genericPoint_spec _), genericPoint_eq_of_isOpenImmersion j]
  exact genericPoint_spec _

/-- If `f` is flat and of finite presentation over an open `W` of the base, it is so over every open
contained in `W`. -/
private theorem flat_finitePresentation_of_isPullback {X Y Z : Scheme.{u}} {f : X ⟶ Y}
    {U W : Y.Opens} (hUW : U ≤ W) {a : Z ⟶ X} {g : Z ⟶ U.toScheme} (h : IsPullback a g f U.ι)
    (hflat : Flat (f ∣_ W)) (hfp : AlgebraicGeometry.FinitePresentation (f ∣_ W)) :
    Flat g ∧ AlgebraicGeometry.FinitePresentation g := by
  rw [← Scheme.homOfLE_ι _ hUW] at h
  have h' := IsPullback.of_right' h (isPullback_morphismRestrict f W).flip
  obtain ⟨_, _, _⟩ := hfp
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) h' hflat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h' ‹_›,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h' ‹_›,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) h' ‹_›⟩

/-! ### The finite universal homeomorphism -/

/-- A universal homeomorphism is stable under base change. -/
private theorem universalHomeomorphism_of_isPullback {P X Y Z : Scheme.{u}}
    {f' : P ⟶ Y} {g' : P ⟶ X} {g : Y ⟶ Z} {f : X ⟶ Z} (h : IsPullback f' g' g f)
    (hg : UniversalHomeomorphism g) : UniversalHomeomorphism g' :=
  ⟨(MorphismProperty.universally_isStableUnderBaseChange
    (topologically @IsHomeomorph)).of_isPullback h hg.universally_isHomeomorph⟩

/-- A finite universal homeomorphism onto an open subscheme `V` of `Y` restricts to one from an open
subscheme `U` of its source to an open subscheme of `Y`. -/
private theorem exists_opens_universalHomeomorphism_restrict {Y₀ V Y : Scheme.{u}} (r : Y₀ ⟶ V)
    [UniversalHomeomorphism r] [IsFinite r] (i : V ⟶ Y) [IsOpenImmersion i] (U : Y₀.Opens)
    [Nonempty U] :
    ∃ (W : Y.Opens) (t : U.toScheme ⟶ W.toScheme), (W : Set Y).Nonempty ∧ IsFinite t ∧
      UniversalHomeomorphism t ∧ t ≫ W.ι = U.ι ≫ r ≫ i := by
  have hr := universalHomeomorphism_isHomeomorph r
  let W : V.Opens := ⟨r '' (U : Set Y₀), hr.isOpenMap _ U.2⟩
  have hW : r ⁻¹ᵁ W = U := SetLike.coe_injective (Set.preimage_image_eq _ hr.injective)
  obtain ⟨x, hx⟩ := ‹Nonempty U›
  refine ⟨i ''ᵁ W, (Y₀.isoOfEq hW).inv ≫ r ∣_ W ≫ (i.isoImage W).hom,
    ⟨i (r x), r x, ⟨x, hx, rfl⟩, rfl⟩, inferInstance, ?_, ?_⟩
  · have := universalHomeomorphism_of_isPullback (isPullback_morphismRestrict r W).flip ‹_›
    exact universalHomeomorphism_comp _ _ (universalHomeomorphism_of_isIso _)
      (universalHomeomorphism_comp _ _ this (universalHomeomorphism_of_isIso _))
  · rw [Category.assoc, Category.assoc, Scheme.Hom.isoImage_hom_ι, morphismRestrict_ι_assoc,
      ← Category.assoc, Y₀.isoOfEq_inv_ι hW]

/-- Let `A` be a domain with fraction field `K` and let `k : Spec A ⟶ Y` be a morphism. There is a
finite universal homeomorphism `s : Spec S ⟶ Spec A`, where `S` is a domain, such that the reduction
of the base change of `X` to `Spec S` has geometrically reduced generic fibre. -/
private theorem exists_finite_universalHomeomorphism_spec {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] {A : CommRingCat.{u}} [IsDomain A] (K : Type u)
    [Field K] [Algebra A K] [IsFractionRing A K] (k : Spec A ⟶ Y) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (s : Spec (.of S) ⟶ Spec A),
      IsFinite s ∧ UniversalHomeomorphism s ∧ ∀ η, IsGenericPoint η Set.univ →
        GeometricallyReduced (((pullback (s ≫ k) f).nilradical.subschemeι ≫
          pullback.fst (s ≫ k) f).fiberToSpecResidueField η) := by
  let q : Spec (.of K) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let p := pullback.fst (q ≫ k) f
  have : IsLocallyNoetherian (pullback (q ≫ k) f) := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(pullback (q ≫ k) f) := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian (pullback (q ≫ k) f) := { }
  -- Over a finite purely inseparable extension `L` of `K` the reduction is geometrically reduced.
  obtain ⟨L, _, _, _, _, hL⟩ :=
    exists_finite_purelyInseparable_extension_geometricallyReduced_reduction K p
      finite_irreducibleComponents_of_isNoetherian
  dsimp only at hL
  rw [Scheme.IdealSheafData.vanishingIdeal_top] at hL
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq' rfl
  obtain ⟨S, _, _, _⟩ := exists_subalgebra_finite_universalHomeomorphism A K L
  let s : Spec (.of S) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A S))
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap S L)) ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ q := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have h := (IsPullback.of_hasPullback p
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).paste_horiz
    (IsPullback.of_hasPullback (q ≫ k) f).flip
  rw [← reassoc_of% hsq] at h
  exact ⟨S, inferInstance, inferInstance, s,
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›), ‹_›,
    geometricallyReduced_fiber_reduction S L
      (IsPullback.of_right' h (IsPullback.of_hasPullback (s ≫ k) f).flip) hL⟩

/-- The assertion of Tag 0550 without flatness and finite presentation: the reduction of the base
change of `X` to `Y'` has geometrically reduced generic fibre, for a finite universal homeomorphism
from an integral affine scheme `Y'` onto a nonempty open subscheme of `Y`. -/
private theorem exists_finite_universalHomeomorphism_geometricallyReduced
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace Y] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (V : Y.Opens) (_ : (V : Set Y).Nonempty) (Y' : Scheme.{u}) (g : Y' ⟶ V.toScheme)
      (_ : IsFinite g) (_ : UniversalHomeomorphism g) (_ : IsIntegral Y') (_ : IsAffine Y'),
      ∀ η : Y', IsGenericPoint η Set.univ →
        GeometricallyReduced (((pullback (g ≫ V.ι) f).nilradical.subschemeι ≫
          pullback.fst (g ≫ V.ι) f).fiberToSpecResidueField η) := by
  let Y₀ := Y.nilradical.subscheme
  let r : Y₀ ⟶ Y := Y.nilradical.subschemeι
  have : UniversalHomeomorphism r := universalHomeomorphism_nilradical_subschemeι Y
  have : IsReduced Y₀ := isReduced_nilradical_subscheme Y
  have : IrreducibleSpace Y₀ :=
    (universalHomeomorphism_isHomeomorph r).homeomorph.irreducibleSpace_iff.2 inferInstance
  have : IsIntegral Y₀ := isIntegral_of_irreducibleSpace_of_isReduced Y₀
  obtain ⟨U, hU, hηU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint Y₀) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have : IsFractionRing Γ(Y₀, U) Y₀.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y₀ U hU
  obtain ⟨S, _, _, s, _, _, hs⟩ := exists_finite_universalHomeomorphism_spec f Y₀.functionField
    (hU.isoSpec.inv ≫ U.ι ≫ r)
  obtain ⟨V, t, hV, _, _, ht⟩ := exists_opens_universalHomeomorphism_restrict r (𝟙 Y) U
  let g : Spec (.of S) ⟶ V.toScheme := s ≫ hU.isoSpec.inv ≫ t
  have hg : s ≫ hU.isoSpec.inv ≫ U.ι ≫ r = g ≫ V.ι := by
    simp only [g, Category.assoc, ht, Category.comp_id]
  exact ⟨V, hV, Spec (.of S), g, inferInstance, universalHomeomorphism_comp _ _ ‹_›
    (universalHomeomorphism_comp _ _ (universalHomeomorphism_of_isIso _) ‹_›), inferInstance,
    inferInstance, hg ▸ hs⟩

/-- The reduction of the base change of `X` along a finite universal homeomorphism is finite and
universally homeomorphic over the restriction of `X`. -/
private theorem isFinite_universalHomeomorphism_reduced_pullback_lift
    {X Y V Y'' : Scheme.{u}} (i : V ⟶ Y) (f : X ⟶ Y) (g : Y'' ⟶ V)
    [IsFinite g] [UniversalHomeomorphism g] :
    let P := pullback (g ≫ i) f
    let r : P.nilradical.subscheme ⟶ P := P.nilradical.subschemeι
    let f' := r ≫ pullback.fst (g ≫ i) f
    let g' : P.nilradical.subscheme ⟶ pullback i f :=
      pullback.lift (f' ≫ g) (r ≫ pullback.snd (g ≫ i) f) (by
        dsimp [f']
        rw [Category.assoc, Category.assoc, pullback.condition]
        rfl)
    IsFinite g' ∧ UniversalHomeomorphism g' := by
  intro P r f' g'
  let eAssoc := pullbackRightPullbackFstIso i f g
  let π : P ⟶ pullback i f := eAssoc.inv ≫ pullback.snd g (pullback.fst i f)
  have hUHπ : UniversalHomeomorphism π :=
    universalHomeomorphism_comp _ _ (universalHomeomorphism_of_isIso eAssoc.inv)
      (universalHomeomorphism_of_isPullback (IsPullback.of_hasPullback g (pullback.fst i f)) ‹_›)
  have hg' : g' = r ≫ π := by
    apply pullback.hom_ext
    · dsimp [g', f', π]
      rw [pullback.lift_fst]
      simp only [Category.assoc]
      exact congrArg (r ≫ ·) <|
        (congrArg (· ≫ g) (pullbackRightPullbackFstIso_inv_fst i f g).symm).trans <|
          (Category.assoc _ _ _).trans (congrArg (eAssoc.inv ≫ ·) pullback.condition)
    · dsimp [g', f', π]
      rw [pullback.lift_snd]
      simp only [Category.assoc]
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
  have : UniversalHomeomorphism r := universalHomeomorphism_nilradical_subschemeι P
  rw [hg']
  exact ⟨inferInstance, universalHomeomorphism_comp _ _ inferInstance hUHπ⟩

/-- A finite type morphism over an irreducible base admits, locally on the base, a finite universal
homeomorphic cover whose reduced pullback is flat and finitely presented with geometrically reduced
generic fibre. -/
@[stacks 0550]
theorem exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace Y]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (V : Y.Opens) (_ : V.1.Nonempty)
      (Y' : Scheme.{u}) (g : Y' ⟶ V.toScheme)
      (_ : IsFinite g) (_ : UniversalHomeomorphism g)
      (_ : IsIntegral Y') (_ : IsAffine Y'),
      let X_V := pullback V.ι f
      let P := pullback (g ≫ V.ι) f
      let X' := P.nilradical.subscheme
      let r : X' ⟶ P := P.nilradical.subschemeι
      let f' : X' ⟶ Y' := r ≫ pullback.fst (g ≫ V.ι) f
      let g' : X' ⟶ X_V := pullback.lift
        (f' ≫ g) (r ≫ pullback.snd (g ≫ V.ι) f) (by
          dsimp [f']
          rw [Category.assoc, Category.assoc, pullback.condition]
          rfl)
      IsFinite g' ∧ UniversalHomeomorphism g' ∧ Flat f' ∧
        AlgebraicGeometry.FinitePresentation f' ∧
        ∀ η : Y', IsGenericPoint η Set.univ →
          GeometricallyReduced (f'.fiberToSpecResidueField η) := by
  obtain ⟨V, -, Y', g, _, _, _, _, hgeo⟩ :=
    exists_finite_universalHomeomorphism_geometricallyReduced f
  let f₀ := (pullback (g ≫ V.ι) f).nilradical.subschemeι ≫ pullback.fst (g ≫ V.ι) f
  obtain ⟨W, hW, hflat, hfp⟩ := exists_dense_open_flat_finitePresentation_structureSheaf f₀
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat hfp
  obtain ⟨x, hx⟩ := hW.nonempty
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := W) hx
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : IsAffine U.toScheme := hU
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨V', t, hV', _, _, ht⟩ := exists_opens_universalHomeomorphism_restrict g V.ι U
  refine ⟨V', hV', U.toScheme, t, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨a, ha⟩ := exists_isPullback_reduction_fst f (g ≫ V.ι) U.ι ht
  obtain ⟨h₁, h₂⟩ := isFinite_universalHomeomorphism_reduced_pullback_lift V'.ι f t
  obtain ⟨h₃, h₄⟩ := flat_finitePresentation_of_isPullback hUW ha hflat hfp
  exact ⟨h₁, h₂, h₃, h₄, geometricallyReduced_genericFiber_of_isPullback_openImmersion ha hgeo⟩

end AlgebraicGeometry
