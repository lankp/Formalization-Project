/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/ClosedFibreGenericPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Generic points of a fibre of a closed subscheme

Let `f : X ⟶ S` be a morphism of schemes, `Z` the closed subscheme of an ideal sheaf `ℐ` and `z` a
generic point of the fibre `Z_s`. Then `𝔪_x` is the radical of `ℐ_x + 𝔪_s 𝒪_{X,x}`, where `x` is the
image of `z`.

## Main definitions

* `DCAG.BaseStalk.baseStalkHom`: for a local ring `A` and a point `x` of `X` over the closed point
  of `Spec A`, the map `A ⟶ 𝒪_{X,x}`.

## Main results

* `DCAG.ClosedFibreGenericPoint.ker_stalkMap_fiberι_comp`: the kernel of `𝒪_{X,x} ⟶ 𝒪_{Z_s,z}`.
* `DCAG.ClosedFibreGenericPoint.radical_stalkIdeal_sup_stalkFibreIdeal`,
  `DCAG.ClosedFibreGenericPoint.radical_under_sup_stalkFibreIdeal`: the radical.
* `DCAG.BaseStalk.essFiniteType_baseStalk`, `DCAG.BaseStalk.flat_of_isFlatOverAt`: finiteness and
  flatness of stalks over `A`.

## References

* [Stacks Project, Tag 0GSI](https://stacks.math.columbia.edu/tag/0GSI)
* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace DCAG.ClosedFibreGenericPoint

/-! ### Generic points -/

/-- A generic point of an irreducible component has no proper generalization. -/
theorem setOf_specializes_eq_singleton {Z : Type*} [TopologicalSpace Z] [T0Space Z]
    {x : Z} (hx : x ∈ genericPoints Z) : {z | z ⤳ x} = {x} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨specializes_rfl, fun z (hz : z ⤳ x) ↦ ?_⟩
  have h1 : closure ({x} : Set Z) ⊆ closure ({z} : Set Z) := hz.closure_subset
  have h2 : closure ({z} : Set Z) ⊆ closure ({x} : Set Z) :=
    hx.2 isIrreducible_singleton.closure h1
  exact (hz.antisymm (specializes_iff_closure_subset.mpr h2)).eq

/-- The local ring at a generic point has only one prime. -/
theorem isPrime_eq_maximalIdeal_of_mem_genericPoints {Z : Scheme.{u}} {x : Z}
    (hx : x ∈ genericPoints Z) (J : Ideal (Z.presheaf.stalk x)) [J.IsPrime] :
    J = maximalIdeal (Z.presheaf.stalk x) := by
  have hinj : Function.Injective (Z.fromSpecStalk x) :=
    (IsPreimmersion.isEmbedding (Z.fromSpecStalk x)).injective
  have hrange : Set.range (Z.fromSpecStalk x) = {x} := by
    rw [Scheme.range_fromSpecStalk, setOf_specializes_eq_singleton hx]
  have key : ∀ a b : ↥(Spec (Z.presheaf.stalk x)), a = b := fun a b ↦ by
    refine hinj ?_
    have ha : (Z.fromSpecStalk x) a ∈ ({x} : Set Z) := hrange ▸ Set.mem_range_self a
    have hb : (Z.fromSpecStalk x) b ∈ ({x} : Set Z) := hrange ▸ Set.mem_range_self b
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  exact congrArg PrimeSpectrum.asIdeal
    (key (⟨J, inferInstance⟩ : ↥(Spec (Z.presheaf.stalk x)))
      (closedPoint (Z.presheaf.stalk x)))

/-- The nilradical of the local ring at a generic point is its maximal ideal. -/
theorem radical_bot_stalk_eq_maximalIdeal {Z : Scheme.{u}} {x : Z} (hx : x ∈ genericPoints Z) :
    (⊥ : Ideal (Z.presheaf.stalk x)).radical = maximalIdeal (Z.presheaf.stalk x) := by
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨bot_le, inferInstance⟩) (le_sInf ?_)
  rintro J ⟨-, hJ⟩
  exact le_of_eq (isPrime_eq_maximalIdeal_of_mem_genericPoints hx J).symm

/-- For a local homomorphism `π : B ⟶ 𝒪_{Z,x}` at a generic point `x`, the radical of the kernel is
the maximal ideal of `B`. -/
theorem radical_ker_eq_maximalIdeal {Z : Scheme.{u}} {x : Z} (hx : x ∈ genericPoints Z)
    {B : Type*} [CommRing B] [IsLocalRing B] (π : B →+* Z.presheaf.stalk x) [IsLocalHom π] :
    (RingHom.ker π).radical = maximalIdeal B := by
  have h1 : RingHom.ker π = (⊥ : Ideal (Z.presheaf.stalk x)).comap π := rfl
  rw [h1, ← Ideal.comap_radical, radical_bot_stalk_eq_maximalIdeal hx,
    IsLocalRing.maximalIdeal_comap π]

/-- Let `ι : Y ⟶ X` be a preimmersion, `f : X ⟶ S` and `z` a point of the fibre `Y_s` with image `x`
in `X`. The kernel of `𝒪_{X,x} ⟶ 𝒪_{Y_s,z}` is `Ker (𝒪_{X,x} ⟶ 𝒪_{Y,x}) + 𝔪_s 𝒪_{X,x}`. -/
theorem ker_stalkMap_fiberι_comp {X S Y : Scheme.{u}} (f : X ⟶ S) (ι : Y ⟶ X)
    [IsPreimmersion ι] (s : S) (z : (ι ≫ f).fiber s) :
    RingHom.ker ((((ι ≫ f).fiberι s) ≫ ι).stalkMap z).hom
      = RingHom.ker (ι.stalkMap ((ι ≫ f).fiberι s z)).hom
        ⊔ f.stalkFibreIdeal (ι ((ι ≫ f).fiberι s z)) := by
  have hcomp : ((((ι ≫ f).fiberι s) ≫ ι).stalkMap z)
      = ι.stalkMap ((ι ≫ f).fiberι s z) ≫ ((ι ≫ f).fiberι s).stalkMap z :=
    Scheme.Hom.stalkMap_comp _ _ _
  have hsurj : Function.Surjective (ι.stalkMap ((ι ≫ f).fiberι s z)).hom :=
    ι.stalkMap_surjective _
  have hgstalk : (ι ≫ f).stalkMap ((ι ≫ f).fiberι s z)
      = f.stalkMap (ι ((ι ≫ f).fiberι s z)) ≫ ι.stalkMap ((ι ≫ f).fiberι s z) :=
    Scheme.Hom.stalkMap_comp _ _ _
  have hfib : (ι ≫ f).stalkFibreIdeal ((ι ≫ f).fiberι s z)
      = Ideal.map (ι.stalkMap ((ι ≫ f).fiberι s z)).hom
        (f.stalkFibreIdeal (ι ((ι ≫ f).fiberι s z))) := by
    rw [Scheme.Hom.stalkFibreIdeal, Scheme.Hom.stalkFibreIdeal, Ideal.map_map]
    congr 1
    exact congrArg CommRingCat.Hom.hom hgstalk
  rw [hcomp]
  have h1 : RingHom.ker (ι.stalkMap ((ι ≫ f).fiberι s z)
        ≫ ((ι ≫ f).fiberι s).stalkMap z).hom
      = Ideal.comap (ι.stalkMap ((ι ≫ f).fiberι s z)).hom
        (RingHom.ker (((ι ≫ f).fiberι s).stalkMap z).hom) := rfl
  refine h1.trans ?_
  rw [(ι ≫ f).ker_stalkMap_fiberι s z, hfib,
    Ideal.comap_map_of_surjective _ hsurj, sup_comm, ← RingHom.ker_eq_comap_bot]

/-- Let `Z` be the closed subscheme of `ℐ` and `z` a point of the fibre `Z_s` with image `x` in `X`.
The kernel of `𝒪_{X,x} ⟶ 𝒪_{Z_s,z}` is `ℐ_x + 𝔪_s 𝒪_{X,x}`. -/
theorem ker_stalkMap_fiberι_comp_subschemeι {X S : Scheme.{u}} (f : X ⟶ S)
    (I : X.IdealSheafData) (s : S) (z : (I.subschemeι ≫ f).fiber s) :
    RingHom.ker ((((I.subschemeι ≫ f).fiberι s) ≫ I.subschemeι).stalkMap z).hom
      = I.stalkIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))
        ⊔ f.stalkFibreIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)) := by
  rw [ker_stalkMap_fiberι_comp f I.subschemeι s z, I.ker_stalkMap_subschemeι]

/-- Let `Z` be the closed subscheme of `ℐ` and `z` a generic point of the fibre `Z_s` with image `x`
in `X`. The radical of `ℐ_x + 𝔪_s 𝒪_{X,x}` is `𝔪_x`. -/
theorem radical_stalkIdeal_sup_stalkFibreIdeal {X S : Scheme.{u}} (f : X ⟶ S)
    (I : X.IdealSheafData) (s : S) (z : (I.subschemeι ≫ f).fiber s)
    (hz : z ∈ genericPoints ((I.subschemeι ≫ f).fiber s)) :
    (I.stalkIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))
        ⊔ f.stalkFibreIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))).radical
      = maximalIdeal (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))) := by
  rw [← ker_stalkMap_fiberι_comp_subschemeι f I s z]
  exact radical_ker_eq_maximalIdeal hz
    ((((I.subschemeι ≫ f).fiberι s) ≫ I.subschemeι).stalkMap z).hom

/-- Let `Z` be the closed subscheme of `ℐ` and `z` a generic point of the fibre `Z_s` with image `x`
in `X`. If `ℐ_x ≤ 𝔮 ≤ 𝔪_x`, then the radical of `𝔮 + 𝔪_s 𝒪_{X,x}` is `𝔪_x`. -/
theorem radical_sup_stalkFibreIdeal_of_stalkIdeal_le {X S : Scheme.{u}} (f : X ⟶ S)
    (I : X.IdealSheafData) (s : S) (z : (I.subschemeι ≫ f).fiber s)
    (hz : z ∈ genericPoints ((I.subschemeι ≫ f).fiber s))
    (q : Ideal (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))))
    (hIq : I.stalkIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)) ≤ q)
    (hqm : q ≤ maximalIdeal (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)))) :
    (q ⊔ f.stalkFibreIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))).radical
      = maximalIdeal (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))) := by
  refine le_antisymm ?_ ?_
  · refine (Ideal.radical_mono
      (sup_le hqm (f.stalkFibreIdeal_le_maximalIdeal _))).trans (le_of_eq ?_)
    exact Ideal.IsPrime.radical (maximalIdeal.isMaximal _).isPrime
  · rw [← radical_stalkIdeal_sup_stalkFibreIdeal f I s z hz]
    exact Ideal.radical_mono (sup_le_sup_right hIq _)

/-- At a point `x` of the closed subscheme of `ℐ`, the ideal `ℐ_x` is contained in `𝔪_x`. -/
theorem stalkIdeal_le_maximalIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (z : I.subscheme) :
    I.stalkIdeal (I.subschemeι z) ≤ maximalIdeal (X.presheaf.stalk (I.subschemeι z)) := by
  refine (I.stalkIdeal_le_ker_stalkMap_subschemeι z).trans ?_
  rw [← IsLocalRing.maximalIdeal_comap (I.subschemeι.stalkMap z).hom]
  exact Ideal.comap_mono bot_le

/-- Let `y` be a point of the closed subscheme of `ℐ` that specializes to `x`. Then `ℐ_x` is
contained in the prime of `𝒪_{X,x}` that belongs to `y`. -/
theorem stalkIdeal_le_comap_maximalIdeal {X : Scheme.{u}} (I : X.IdealSheafData) {x y : X}
    (h : y ⤳ x) (hy : y ∈ I.support) :
    I.stalkIdeal x
      ≤ (maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨z, rfl⟩ := (I.range_subschemeι ▸ hy : y ∈ Set.range I.subschemeι)
  refine iSup_le fun U ↦ Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_
  rw [Ideal.mem_comap, Ideal.mem_comap,
    DCAG.ModuleStalkSpecialization.ringGerm_stalkSpecializes_apply U.2 h a]
  exact stalkIdeal_le_maximalIdeal I z (I.germ_mem_stalkIdeal U.1 (h.mem_open U.1.1.2 U.2) ha)

/-- Let `Z` be the closed subscheme of `ℐ`, `z` a generic point of the fibre `Z_s` with image `x` in
`X`, and `y` a point of `Z` that specializes to `x`. For the prime `𝔮` of `𝒪_{X,x}` that belongs to
`y`, the radical of `𝔮 + 𝔪_s 𝒪_{X,x}` is `𝔪_x`. -/
theorem radical_under_sup_stalkFibreIdeal {X S : Scheme.{u}} (f : X ⟶ S)
    (I : X.IdealSheafData) (s : S) (z : (I.subschemeι ≫ f).fiber s)
    (hz : z ∈ genericPoints ((I.subschemeι ≫ f).fiber s))
    {y : X} (hy : y ∈ I.support)
    (h : y ⤳ I.subschemeι ((I.subschemeι ≫ f).fiberι s z)) :
    letI : Algebra (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)))
        (X.presheaf.stalk y) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    (((maximalIdeal (X.presheaf.stalk y)).under
          (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))))
        ⊔ f.stalkFibreIdeal (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))).radical
      = maximalIdeal (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z))) := by
  let : Algebra (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)))
      (X.presheaf.stalk y) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have hprime : ((maximalIdeal (X.presheaf.stalk y)).under
      (X.presheaf.stalk (I.subschemeι ((I.subschemeι ≫ f).fiberι s z)))).IsPrime :=
    Ideal.comap_isPrime _ _
  exact radical_sup_stalkFibreIdeal_of_stalkIdeal_le f I s z hz _
    (stalkIdeal_le_comap_maximalIdeal I h hy) (IsLocalRing.le_maximalIdeal hprime.ne_top)

/-- The image in `X` of a point of the fibre of `ι ≫ f` over `s` lies over `s`. -/
theorem apply_fiberι_comp {X S Y : Scheme.{u}} (f : X ⟶ S) (ι : Y ⟶ X) (s : S)
    (z : (ι ≫ f).fiber s) : f (ι ((ι ≫ f).fiberι s z)) = s := by
  have h : (ι ≫ f) ((ι ≫ f).fiberι s z) = s :=
    ((ι ≫ f).range_fiberι s ▸ Set.mem_range_self z : (ι ≫ f).fiberι s z ∈ (ι ≫ f) ⁻¹' {s})
  rwa [Scheme.Hom.comp_apply] at h

/-- A point `y` lies in the closed subscheme of its closure. -/
theorem mem_support_vanishingIdeal_closure {X : Scheme.{u}} (y : X) :
    y ∈ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))).support := by
  change y ∈ ((Scheme.IdealSheafData.vanishingIdeal
    (Closeds.closure ({y} : Set X))).support : Set X)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact subset_closure rfl

/-- A point `y` specializes to every point of the closed subscheme of its closure. -/
theorem specializes_subschemeι_vanishingIdeal_closure {X : Scheme.{u}} (y : X)
    (z : (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))).subscheme) :
    y ⤳ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))).subschemeι z := by
  have h1 : (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({y} : Set X))).subschemeι z
      ∈ ((Scheme.IdealSheafData.vanishingIdeal
        (Closeds.closure ({y} : Set X))).support : Set X) := by
    rw [← (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({y} : Set X))).range_subschemeι]
    exact Set.mem_range_self z
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
  exact specializes_iff_mem_closure.mpr h1

end DCAG.ClosedFibreGenericPoint

namespace DCAG.BaseStalk

variable {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}}

/-- For a local ring `A` and a point `x` of `X` over the closed point of `Spec A`, the isomorphism
of `A` with the local ring of `Spec A` at `f x`. -/
noncomputable def baseStalkIso (f : X ⟶ Spec (.of A)) (x : X) (hx : f x = closedPoint A) :
    CommRingCat.of A ≅ (Spec (.of A)).presheaf.stalk (f x) :=
  (stalkClosedPointIso (.of A)).symm ≪≫
    (Spec (.of A)).presheaf.stalkCongr (Inseparable.of_eq hx.symm)

/-- For a point `x` of `X` over the closed point of `Spec A`, the map `A ⟶ 𝒪_{X,x}`. -/
noncomputable def baseStalkHom (f : X ⟶ Spec (.of A)) (x : X) (hx : f x = closedPoint A) :
    CommRingCat.of A ⟶ X.presheaf.stalk x :=
  (baseStalkIso f x hx).hom ≫ f.stalkMap x

/-- For a point `x` of `X` over the closed point of `Spec A`, the stalk of an `𝒪_X`-module at `x` as
an `A`-module. -/
@[instance_reducible]
noncomputable def baseStalkModule (f : X ⟶ Spec (.of A)) (F : X.Modules) (x : X)
    (hx : f x = closedPoint A) : Module A (F.presheaf.stalk x) :=
  letI := DCAG.ModuleStalkSpecialization.stalkModule F x
  Module.compHom _ (baseStalkHom f x hx).hom

/-- The map `A ⟶ 𝒪_{Spec A, f x}` is bijective. -/
private theorem bijective_baseStalkIso (f : X ⟶ Spec (.of A)) (x : X) (hx : f x = closedPoint A) :
    Function.Bijective (baseStalkIso f x hx).hom.hom :=
  ConcreteCategory.bijective_of_isIso (baseStalkIso f x hx).hom

/-- The map `A ⟶ 𝒪_{Spec A, f x}` is local. -/
theorem isLocalHom_baseStalkIso (f : X ⟶ Spec (.of A)) (x : X) (hx : f x = closedPoint A) :
    IsLocalHom (baseStalkIso f x hx).hom.hom :=
  IsLocalHom.of_surjective _ (bijective_baseStalkIso f x hx).2

/-- The map `A ⟶ 𝒪_{X,x}` is local. -/
theorem isLocalHom_baseStalkHom (f : X ⟶ Spec (.of A)) (x : X) (hx : f x = closedPoint A) :
    IsLocalHom (baseStalkHom f x hx).hom := by
  have := isLocalHom_baseStalkIso f x hx
  exact RingHom.isLocalHom_comp (f.stalkMap x).hom (baseStalkIso f x hx).hom.hom

/-- The ideal `𝔪_A 𝒪_{X,x}` is the ideal of the fibre through `x`. -/
theorem map_maximalIdeal_baseStalkHom (f : X ⟶ Spec (.of A)) (x : X)
    (hx : f x = closedPoint A) :
    Ideal.map (baseStalkHom f x hx).hom (maximalIdeal A) = f.stalkFibreIdeal x := by
  let _ := isLocalHom_baseStalkIso f x hx
  have hm : Ideal.map (baseStalkIso f x hx).hom.hom (maximalIdeal A)
      = maximalIdeal ((Spec (.of A)).presheaf.stalk (f x)) := by
    rw [← IsLocalRing.maximalIdeal_comap (baseStalkIso f x hx).hom.hom]
    exact Ideal.map_comap_of_surjective _ (bijective_baseStalkIso f x hx).2 _
  rw [Scheme.Hom.stalkFibreIdeal, ← hm, Ideal.map_map, baseStalkHom, CommRingCat.hom_comp]

/-- Let `f : X ⟶ Spec A` be locally of finite type and `x` a point over the closed point. Then
`𝒪_{X,x}` is essentially of finite type over `A`. -/
theorem essFiniteType_baseStalk (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] (x : X)
    (hx : f x = closedPoint A) :
    letI : Algebra A (X.presheaf.stalk x) := (baseStalkHom f x hx).hom.toAlgebra
    Algebra.EssFiniteType A (X.presheaf.stalk x) := by
  let : Algebra A ((Spec (.of A)).presheaf.stalk (f x)) :=
    (baseStalkIso f x hx).hom.hom.toAlgebra
  let : Algebra ((Spec (.of A)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let : Algebra A (X.presheaf.stalk x) := (baseStalkHom f x hx).hom.toAlgebra
  have : IsScalarTower A ((Spec (.of A)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have h1 : Algebra.EssFiniteType A ((Spec (.of A)).presheaf.stalk (f x)) :=
    Algebra.EssFiniteType.of_surjective (Algebra.ofId A _)
      (bijective_baseStalkIso f x hx).2
  have h2 : Algebra.EssFiniteType ((Spec (.of A)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    AlgebraicGeometry.LocallyOfFiniteType.stalkMap f x
  exact Algebra.EssFiniteType.comp A ((Spec (.of A)).presheaf.stalk (f x)) _

/-- Let `ℱ` be an `𝒪_X`-module that is flat over `Spec A` at a point `x` over the closed point. Then
`ℱ_x` is flat over `A`. -/
theorem flat_of_isFlatOverAt (f : X ⟶ Spec (.of A)) (F : X.Modules) (x : X)
    (hx : f x = closedPoint A)
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x) :
    letI := baseStalkModule f F x hx
    Module.Flat A (F.presheaf.stalk x) := by
  let : Algebra A ((Spec (.of A)).presheaf.stalk (f x)) :=
    (baseStalkIso f x hx).hom.hom.toAlgebra
  let := DCAG.ModuleStalkSpecialization.stalkModule F x
  let hR : Module ((Spec (.of A)).presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let := baseStalkModule f F x hx
  have htower : IsScalarTower A ((Spec (.of A)).presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hflatA : Module.Flat A ((Spec (.of A)).presheaf.stalk (f x)) :=
    Module.Flat.of_linearEquiv (R := A) (M := A)
      (LinearEquiv.ofBijective (Algebra.linearMap A _)
        (bijective_baseStalkIso f x hx)).symm
  have hflatR : Module.Flat ((Spec (.of A)).presheaf.stalk (f x)) (F.presheaf.stalk x) := hF
  exact Module.Flat.trans A ((Spec (.of A)).presheaf.stalk (f x)) (F.presheaf.stalk x)

end DCAG.BaseStalk
