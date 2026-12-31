/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/GenericallyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.QuasiFinite.GenericFiniteness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.PropertiesOfSchemes.GenericPoints

/-!
# Generically finite morphisms

Let `f : X ⟶ Y` be a morphism of schemes locally of finite type and `η` the generic point of an
irreducible component of `Y`. The fibre over `η` is finite if and only if `f` is finite on suitable
affine opens.

## Main results

* `AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_opens_isFinite`: for `f`
  quasi-separated, an affine open containing the fibre is finite over an affine neighbourhood of
  `η`.
* `AlgebraicGeometry.finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict`: for `f`
  quasi-compact and quasi-separated, `f` is finite over an affine neighbourhood of `η`.

## References

* [Stacks Project, Tag 02NW](https://stacks.math.columbia.edu/tag/02NW)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-- A point whose image under an open embedding is the generic point of an irreducible component is
the generic point of an irreducible component. -/
private lemma closure_singleton_mem_irreducibleComponents_of_isOpenEmbedding {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {e : A → B} (he : IsOpenEmbedding e) {a : A}
    (h : closure {e a} ∈ irreducibleComponents B) : closure {a} ∈ irreducibleComponents A := by
  have hpre : e ⁻¹' closure {e a} = closure {a} := by
    rw [he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact he.injective.eq_iff
  rw [← hpre]
  exact preimage_mem_irreducibleComponents h he ⟨e a, subset_closure (by simp), a, rfl⟩

/-- The basic open of the image of a section `g` lies over the basic open of `g`. -/
private lemma basicOpen_appLE_le_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    {V : Y.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (g : Γ(Y, V)) :
    X.basicOpen (f.appLE V U hUV g) ≤ f ⁻¹ᵁ Y.basicOpen g := by
  rw [Scheme.basicOpen_appLE]
  exact inf_le_right

/-- A point of `U` that maps into the basic open of `g` lies in the basic open of the image of `g`.
-/
private lemma mem_basicOpen_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hUV : U ≤ f ⁻¹ᵁ V) (g : Γ(Y, V)) {x : X} (hx : x ∈ U) (hfx : f x ∈ Y.basicOpen g) :
    x ∈ X.basicOpen (f.appLE V U hUV g) := by
  rw [Scheme.basicOpen_appLE]
  exact ⟨hx, hfx⟩

/-- The prime of an affine open given by the generic point of an irreducible component is minimal.
-/
private lemma minimal_prime_of_generic {Y : Scheme.{u}} (V : Y.affineOpens)
    (η : Y) (hη : η ∈ genericPoints Y) (hηV : η ∈ V.1) :
    (V.2.primeIdealOf ⟨η, hηV⟩).asIdeal ∈ minimalPrimes Γ(Y,V.1) := by
  let q := V.2.primeIdealOf ⟨η,hηV⟩
  have hq : V.2.fromSpec q = η := V.2.fromSpec_primeIdealOf ⟨η,hηV⟩
  have := V.2.isOpenImmersion_fromSpec
  have he : IsOpenEmbedding V.2.fromSpec := V.2.fromSpec.isOpenEmbedding
  have hirr : closure {q} ∈ irreducibleComponents (PrimeSpectrum Γ(Y,V.1)) := by
    apply closure_singleton_mem_irreducibleComponents_of_isOpenEmbedding he
    rw [hq]
    exact hη
  exact (PrimeSpectrum.vanishingIdeal_singleton q).symm ▸
    PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr hirr

/-- If the fibre over a point of an affine open `V` is finite, only finitely many primes of an
affine open over `V` lie over the prime of this point. -/
private lemma finite_primesOver_of_finite_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (η : Y) (hηV : η ∈ V.1) (hfin : (f ⁻¹' {η}).Finite) :
    {q : PrimeSpectrum Γ(X, U.1) | q.comap (f.appLE V.1 U.1 hUV).hom =
      V.2.primeIdealOf ⟨η, hηV⟩}.Finite := by
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen V.1 := V.2
  apply Set.Finite.of_finite_image (f := fun q : PrimeSpectrum Γ(X, U.1) => hU.fromSpec q)
  · apply hfin.subset
    rintro x ⟨q, hq, rfl⟩
    change f (hU.fromSpec q) = η
    have hmap := congrArg (fun k : Spec (CommRingCat.of Γ(X, U.1)) ⟶ Y => k q)
      (hV.SpecMap_appLE_fromSpec f hU hUV)
    simp only at hmap
    have hmap' : hV.fromSpec (q.comap (f.appLE V.1 U.1 hUV).hom) = f (hU.fromSpec q) := hmap
    rw [hq, hV.fromSpec_primeIdealOf] at hmap'
    exact hmap'.symm
  · exact hU.fromSpec.isOpenEmbedding.injective.injOn

/-- If the fibre over a point of an affine open `V` is finite, the set of primes over the prime
ideal of this point in an affine open over `V` is finite. -/
private lemma finite_primesOver_of_finite_fiber' {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (η : Y) (hηV : η ∈ V.1) (hfin : (f ⁻¹' {η}).Finite) :
    letI : Algebra Γ(Y,V.1) Γ(X,U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
    ((V.2.primeIdealOf ⟨η,hηV⟩).asIdeal.primesOver Γ(X,U.1)).Finite := by
  let : Algebra Γ(Y,V.1) Γ(X,U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  let p := (V.2.primeIdealOf ⟨η,hηV⟩).asIdeal
  apply ((finite_primesOver_of_finite_fiber f U V hUV η hηV hfin).image
    PrimeSpectrum.asIdeal).subset
  intro q hq
  change q.IsPrime ∧ q.LiesOver p at hq
  obtain ⟨hqprime,hqlies⟩ := hq
  refine ⟨⟨q,hqprime⟩, ?_, rfl⟩
  exact PrimeSpectrum.ext ((Ideal.liesOver_iff q p).mp hqlies).symm

/-- A finite map of coordinate rings makes the induced morphism of affine charts finite. -/
private lemma isFinite_resLE_of_finite_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (hr : (f.appLE V.1 U.1 hUV).hom.Finite) : IsFinite (f.resLE V.1 U.1 hUV) := by
  have : IsFinite (Spec.map (f.appLE V.1 U.1 hUV)) :=
    (IsFinite.SpecMap_iff _).mpr hr
  have hiU : IsFinite U.1.toSpecΓ := by rw [← U.2.isoSpec_hom]; infer_instance
  have hiV : IsFinite V.1.toSpecΓ := by rw [← V.2.isoSpec_hom]; infer_instance
  have hcomp : IsFinite (f.resLE V.1 U.1 hUV ≫ V.1.toSpecΓ) := by
    rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE]; infer_instance
  exact IsFinite.comp_iff.mp hcomp

/-- If the fibre over a generic point `η` is finite, the morphism of affine opens is finite over a
basic open that contains `η`. -/
private lemma exists_finite_basicOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (U : X.affineOpens) (V : Y.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1) (η : Y) (hη : η ∈ genericPoints Y)
    (hηV : η ∈ V.1) (hfin : (f ⁻¹' {η}).Finite) :
    ∃ g : Γ(Y,V.1), η ∈ Y.basicOpen g ∧
      IsFinite (f.resLE (Y.basicOpen g)
        (X.basicOpen (f.appLE V.1 U.1 hUV g)) (by simp [Scheme.basicOpen_appLE])) := by
  let R := Γ(Y,V.1)
  let S := Γ(X,U.1)
  let : Algebra R S := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  have hft : Algebra.FiniteType R S :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE V.2 U.2 hUV)
  let p := (V.2.primeIdealOf ⟨η,hηV⟩).asIdeal
  have hmin : p ∈ minimalPrimes R := minimal_prime_of_generic V η hη hηV
  have hpr : (p.primesOver S).Finite :=
    finite_primesOver_of_finite_fiber' f U V hUV η hηV hfin
  obtain ⟨g, hg, hgf⟩ :=
    Algebra.exists_localization_away_map_finite_of_mem_minimalPrimes_of_finite_primesOver hmin hpr
  let W : Y.affineOpens := ⟨Y.basicOpen g, V.2.basicOpen g⟩
  let t := f.appLE V.1 U.1 hUV g
  let T : X.affineOpens := ⟨X.basicOpen t, U.2.basicOpen t⟩
  refine ⟨g, ?_, ?_⟩
  · have hq : V.2.primeIdealOf ⟨η,hηV⟩ ∈ PrimeSpectrum.basicOpen g := by
      simpa only [PrimeSpectrum.mem_basicOpen] using hg
    have hm : V.2.fromSpec (V.2.primeIdealOf ⟨η,hηV⟩) ∈ Y.basicOpen g := by
      change V.2.primeIdealOf ⟨η,hηV⟩ ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen g
      rw [V.2.fromSpec_preimage_basicOpen]
      exact hq
    simpa [W, V.2.fromSpec_primeIdealOf] using hm
  · have : IsLocalization.Away g Γ(Y,Y.basicOpen g) := V.2.isLocalization_basicOpen g
    have : IsLocalization.Away t Γ(X,X.basicOpen t) := U.2.isLocalization_basicOpen t
    exact isFinite_resLE_of_finite_appLE f T W (basicOpen_appLE_le_preimage f hUV g) (by
      change (f.appLE (Y.basicOpen g)
        (X.basicOpen (f.appLE V.1 U.1 hUV g)) _).hom.Finite
      rw [V.2.appLE_eq_away_map f U.2 hUV g]
      exact hgf _ _)

/-- Finiteness of the morphism of opens is preserved if the open of the target is made smaller. -/
private lemma isFinite_resLE_inf_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : X.Opens} {V W : Y.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hWV : W ≤ V)
    (hfin : IsFinite (f.resLE V U hUV)) :
    IsFinite (f.resLE W (U ⊓ f ⁻¹ᵁ W) inf_le_right) := by
  let g := f.resLE W (U ⊓ f ⁻¹ᵁ W) inf_le_right
  let iU := X.homOfLE (inf_le_left : U ⊓ f ⁻¹ᵁ W ≤ U)
  let iV := Y.homOfLE hWV
  let f0 := f.resLE V U hUV
  have H : iU ≫ f0 = g ≫ iV := by
    apply (cancel_mono V.ι).mp
    simp [g,iU,iV,f0, Scheme.Hom.resLE_comp_ι]
  have H' : f0 ⁻¹ᵁ iV.opensRange = iU.opensRange := by
    ext x
    simp only [Scheme.opensRange_homOfLE, Scheme.Hom.resLE_preimage, Opens.map_coe,
      Scheme.Hom.coe_image, Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Opens.coe_inf,
      Set.preimage_inter, Set.mem_inter_iff, f0, iV, iU]
    constructor
    · rintro ⟨x₁, hx₁, hxeq⟩
      exact ⟨x.2, hxeq ▸ hx₁⟩
    · rintro ⟨-, hx⟩
      exact ⟨⟨f (U.ι x), hWV hx⟩, hx, rfl⟩
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (IsOpenImmersion.isPullback g iU iV f0 H H').flip hfin

/-- A point that specializes to the generic point of an irreducible component is this point. -/
private lemma eq_of_specializes_generic {Y : Scheme.{u}} {η y : Y}
    (hη : η ∈ genericPoints Y) (hy : y ⤳ η) : y = η := by
  have hsub : closure ({η} : Set Y) ⊆ closure {y} := hy.closure_subset
  have heq : closure ({η} : Set Y) = closure {y} :=
    subset_antisymm hsub (hη.2 (isIrreducible_singleton.closure) hsub)
  exact Inseparable.eq (hy.antisymm (specializes_iff_closure_subset.mpr heq.symm.le))

/-- A point of a finite fibre over a generic point is a generic point. -/
private lemma generic_of_finite_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (η : Y) (hη : η ∈ genericPoints Y)
    (hfin : (f ⁻¹' {η}).Finite) {x : X} (hx : f x = η) :
    x ∈ genericPoints X := by
  have : Finite (f.fiber η) := (f.fiberHomeo η).finite_iff.mpr hfin
  have : DiscreteTopology (f ⁻¹' {η}) := (f.fiberHomeo η).discreteTopology
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let z : genericPoints X := genericPoints.ofComponent C
  have hzC : IsGenericPoint (z : X) C.1 := genericPoints.isGenericPoint_ofComponent C
  have hzx : (z : X) ⤳ x := hzC.specializes mem_irreducibleComponent
  have hzη : f (z : X) = η :=
    eq_of_specializes_generic hη (by simpa [hx] using hzx.map f.continuous)
  have hzsub : (⟨(z : X), hzη⟩ : f ⁻¹' {η}) ⤳ ⟨x,hx⟩ :=
    (subtype_specializes_iff _ _).mpr hzx
  have hzxEq : (z : X) = x := congrArg Subtype.val (specializes_iff_eq.mp hzsub)
  exact hzxEq ▸ z.2

/-- A generic point of `X` in an open subscheme is a generic point of the open subscheme. -/
private lemma generic_of_open {X : Scheme.{u}} (U : X.Opens) (x : X)
    (hx : x ∈ U) (hgen : x ∈ genericPoints X) :
    (⟨x,hx⟩ : U.toScheme) ∈ genericPoints U.toScheme := by
  let y : U.toScheme := ⟨x,hx⟩
  exact closure_singleton_mem_irreducibleComponents_of_isOpenEmbedding
    (e := U.ι) U.ι.isOpenEmbedding (a := y) hgen

/-- For a quasi-separated morphism, a finite fibre over a generic point lies in an affine open that
is finite over an affine neighbourhood of this point. -/
private lemma finite_one_forward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiSeparated f]
    (η : Y) (hη : η ∈ genericPoints Y) (h : (f ⁻¹' {η}).Finite) :
    ∃ (V : Y.affineOpens) (U : X.affineOpens)
      (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
      (η ∈ V.1) ∧ (f ⁻¹' {η} ⊆ U.1) ∧ IsFinite (f.resLE V.1 U.1 hUV) := by
  classical
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hηV₀, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let V : Y.affineOpens := ⟨V₀, hV₀⟩
  let S : X.Opens := f ⁻¹ᵁ V.1
  have : IsAffine V.1.toScheme := V.2
  have : QuasiSeparatedSpace V.1.toScheme := quasiSeparatedSpace_of_isAffine _
  have : QuasiSeparatedSpace S.toScheme := quasiSeparatedSpace_of_quasiSeparated (f ∣_ V.1)
  let F := f ⁻¹' {η}
  have : Finite F := h.to_subtype
  let E : F → S.toScheme := fun x => ⟨x.1, by simpa [S, show f x.1 = η from x.2] using hηV₀⟩
  have hEgen (i : F) : E i ∈ genericPoints S.toScheme :=
    generic_of_open S i.1 (E i).2 (generic_of_finite_fiber f η hη h i.2)
  have hEinj : Function.Injective E := fun i j hij =>
    Subtype.ext (congrArg (fun z : S.toScheme => z.1) hij)
  have hZinj : Function.Injective (fun i : F => closure ({E i} : Set S.toScheme)) :=
    fun i j hij => hEinj (inseparable_iff_closure_eq.mpr hij).eq
  obtain ⟨U₀, hU₀aff, hU₀mem⟩ :=
    exists_affine_open_containing_generic_points
      (X := S.toScheme) (Z := fun i : F => closure ({E i} : Set S.toScheme))
      hEgen hZinj E (fun i => rfl)
  let Ubase : X.affineOpens := ⟨S.ι ''ᵁ U₀,
    (S.ι.isAffineOpen_iff_of_isOpenImmersion).mpr hU₀aff⟩
  have hUV : Ubase.1 ≤ f ⁻¹ᵁ V.1 := S.ι_image_le U₀
  have hcover : f ⁻¹' {η} ⊆ Ubase.1 := fun x hx => ⟨E ⟨x, hx⟩, hU₀mem ⟨x, hx⟩, rfl⟩
  obtain ⟨g, hηg, hgfin⟩ := exists_finite_basicOpen f Ubase V hUV η hη hηV₀ h
  exact ⟨⟨Y.basicOpen g, V.2.basicOpen g⟩,
    ⟨X.basicOpen (f.appLE V.1 Ubase.1 hUV g), Ubase.2.basicOpen _⟩,
    basicOpen_appLE_le_preimage f hUV g, hηg,
    fun x hx => mem_basicOpen_appLE f hUV g (hcover hx) ((show f x = η from hx).symm ▸ hηg), hgfin⟩

/-- If an open `U` of the source of a quasi-compact morphism `f` contains the fibre over a generic
point `η`, it contains the preimage of an open neighbourhood of `η`. -/
theorem exists_open_preimage_le_of_fiber_subset {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    {η : Y} (hη : η ∈ genericPoints Y) {U : X.Opens} (hU : f ⁻¹' {η} ⊆ U) :
    ∃ N : Y.Opens, η ∈ N ∧ f ⁻¹ᵁ N ≤ U := by
  let I : X.IdealSheafData := .vanishingIdeal ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have hI : Set.range I.subschemeι = (U : Set X)ᶜ := by
    simp [I, Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨N, hηN, hN⟩ := exists_open_nhds_disjoint_range_of_quasiCompact
      (I.subschemeι ≫ f) η hη <| by
    rintro ⟨z, hz⟩
    exact (hI.le ⟨z, rfl⟩ : I.subschemeι z ∈ (U : Set X)ᶜ) (hU hz)
  refine ⟨N, hηN, fun x hx => by_contra fun hxU => ?_⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι := hI.ge hxU
  exact (hN.le (show z ∈ (I.subschemeι ≫ f) ⁻¹ᵁ N from hx) :)

/-- A quasi-compact and quasi-separated morphism with finite fibre over a generic point is finite
over an affine neighbourhood of this point. -/
private lemma finite_restrict_forward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f]
    (η : Y) (hη : η ∈ genericPoints Y) (h : (f ⁻¹' {η}).Finite) :
    ∃ V : Y.affineOpens, (η ∈ V.1) ∧ IsFinite (f ∣_ V.1) := by
  obtain ⟨V, U, hUV, hηV, hcover, hfin⟩ := finite_one_forward f η hη h
  obtain ⟨N, hηN, hNU⟩ := exists_open_preimage_le_of_fiber_subset f hη hcover
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hηW₀, hW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show η ∈ V.1 ⊓ N from ⟨hηV, hηN⟩) (V.1 ⊓ N).2
  let W : Y.affineOpens := ⟨W₀, hW₀⟩
  have hWV : W.1 ≤ V.1 := fun x hx => (hW hx).1
  have hsub : f ⁻¹ᵁ W.1 ≤ U.1 := fun x hx => hNU (hW hx).2
  have hfin' := isFinite_resLE_inf_preimage f hUV hWV hfin
  have heq : U.1 ⊓ f ⁻¹ᵁ W.1 = f ⁻¹ᵁ W.1 := inf_eq_right.mpr hsub
  have hfin'' : IsFinite (f.resLE W.1 (f ⁻¹ᵁ W.1) le_rfl) :=
    (f.resLE_congr (inf_le_right : U.1 ⊓ f ⁻¹ᵁ W.1 ≤ f ⁻¹ᵁ W.1)
      rfl heq @IsFinite).mp hfin'
  refine ⟨W, hηW₀, ?_⟩
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hfin''

/-- A fibre covered by finitely many affine opens that are finite over a common affine neighbourhood
is finite. -/
private lemma finite_preimage_singleton_of_affine_cover_isFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) (η : Y)
    (n : ℕ) (U : Fin n → X.affineOpens) (V : Y.affineOpens)
    (hηV : η ∈ V.1) (hcover : f ⁻¹' {η} ⊆ ⋃ i, (U i).1)
    (hfin : ∀ i, ∃ hUi : (U i).1 ≤ f ⁻¹ᵁ V.1,
      IsFinite (f.resLE V.1 (U i).1 hUi)) :
    (f ⁻¹' {η}).Finite := by
  refine (Set.finite_iUnion (f := fun i ↦ f ⁻¹' {η} ∩ (U i).1) ?_).subset ?_
  · intro i
    obtain ⟨hUi, hi⟩ := hfin i
    let g := f.resLE V.1 (U i).1 hUi
    have : IsFinite g := hi
    have hf := g.finite_preimage_singleton ⟨η, hηV⟩
    exact hf.image (fun x : (U i).1 ↦ (x : X)) |>.subset (by
      rintro x ⟨hx, hxi⟩
      refine ⟨⟨x, hxi⟩, ?_, rfl⟩
      apply Subtype.ext
      simpa [g] using hx)
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩

/-- **Stacks 02NW, (1) ⟺ (3).** For a quasi-separated morphism locally of finite type, the fibre
over a generic point is finite if and only if it lies in an affine open that is finite over an
affine neighbourhood of the point. -/
@[stacks 02NW "condition (3)"]
theorem finite_preimage_singleton_iff_exists_affine_opens_isFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiSeparated f]
    (η : Y) (hη : η ∈ genericPoints Y) :
    (f ⁻¹' {η}).Finite ↔
      ∃ (V : Y.affineOpens) (U : X.affineOpens)
        (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
        (η ∈ V.1) ∧ (f ⁻¹' {η} ⊆ U.1) ∧ IsFinite (f.resLE V.1 U.1 hUV) := by
  constructor
  · exact finite_one_forward f η hη
  · rintro ⟨V, U, hUV, hηV, hcover, hfin⟩
    exact finite_preimage_singleton_of_affine_cover_isFinite f η 1 (fun _ ↦ U) V hηV
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hcover hx⟩) (fun _ ↦ ⟨hUV, hfin⟩)

/-- **Stacks 02NW, (1) ⟺ (4).** For a quasi-compact and quasi-separated morphism locally of finite
type, the fibre over a generic point is finite if and only if the morphism is finite over an affine
neighbourhood of the point. -/
@[stacks 02NW "condition (4)", stacks 03S1 "forward direction over an affine open"]
theorem finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    [QuasiSeparated f] (η : Y) (hη : η ∈ genericPoints Y) :
    (f ⁻¹' {η}).Finite ↔
      ∃ V : Y.affineOpens, (η ∈ V.1) ∧ IsFinite (f ∣_ V.1) := by
  constructor
  · exact finite_restrict_forward f η hη
  · rintro ⟨V, hηV, hfin⟩
    have : IsFinite (f ∣_ V.1) := hfin
    have hf := (f ∣_ V.1).finite_preimage_singleton ⟨η, hηV⟩
    exact hf.image (fun x : (f ⁻¹ᵁ V.1 : Scheme) ↦ x.1) |>.subset (by
      intro x hx
      have hfx : f x = η := by simpa using hx
      have hxV : x ∈ f ⁻¹ᵁ V.1 := by simpa [hfx] using hηV
      let x' : (f ⁻¹ᵁ V.1).toScheme := ⟨x, hxV⟩
      refine ⟨x', ?_, rfl⟩
      exact Subtype.ext ((morphismRestrict_base_coe f V.1 x').trans hfx))

end AlgebraicGeometry
