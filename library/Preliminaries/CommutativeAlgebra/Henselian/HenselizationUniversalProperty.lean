/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/HenselizationUniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CommutativeAlgebra.Etale.ModuloPowers
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The universal property of the henselization

Let `R` be a local ring, `Rh` a local `R`-algebra that is a filtered colimit of étale `R`-algebras
with the same residue field, and `Sh` a henselian local ring with a local homomorphism `R → Sh`.

## Main definitions

* `HenselianLocalRing.indEtaleAlgHom`: the `R`-algebra map `Rh → Sh`.

## Main results

* `HenselianLocalRing.isLocalHom_indEtaleAlgHom`: it is a local homomorphism.
* `HenselianLocalRing.indEtaleAlgHom_unique`: it is the only local `R`-algebra map `Rh → Sh`.

## References

* [Stacks Project, Tag 04GN](https://stacks.math.columbia.edu/tag/04GN)
* [Stacks Project, Tag 04GS](https://stacks.math.columbia.edu/tag/04GS)
* [Stacks Project, Tag 08HR](https://stacks.math.columbia.edu/tag/08HR)
-/

@[expose] public section

universe u v w

namespace DCAG.Henselian.HenselizationUnique

open CategoryTheory IsLocalRing DCAG.Henselian.EtaleLifting

/-- A ring map between local rings is local exactly when it pulls the maximal ideal back to the
maximal ideal. -/
@[ega "0 1.0.7" "partial"]
private theorem isLocalHom_iff_maximalIdeal_eq_comap {R S F : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [FunLike F R S] [RingHomClass F R S] (f : F) :
    IsLocalHom f ↔ maximalIdeal R = (maximalIdeal S).comap f := by
  simp only [Ideal.ext_iff, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
  exact ⟨fun hf a => ⟨fun hu => hu.map f, hf.map_nonunit a⟩, fun h => ⟨fun a ha => (h a).2 ha⟩⟩

/-- The residue field extension of a local `R`-algebra `Rh` with `R → Rh` local is trivial as soon
as every element of `Rh` agrees modulo `𝔪 Rh` with one coming from `R`. -/
private theorem bijective_residueFieldMapFib {R : Type u} {Rh : Type v} [CommRing R] [CommRing Rh]
    [IsLocalRing R] [IsLocalRing Rh] [Algebra R Rh]
    (hpq : maximalIdeal R = (maximalIdeal Rh).comap (algebraMap R Rh))
    (hgen : ∀ x : Rh, ∃ r : R, x - algebraMap R Rh r ∈ maximalIdeal Rh) :
    Function.Bijective (residueFieldMapFib (maximalIdeal R) (maximalIdeal Rh) hpq) := by
  refine ⟨(residueFieldMapFib _ _ hpq).injective, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.algebraMap_residueField_surjective (maximalIdeal Rh) y
  obtain ⟨r, hr⟩ := hgen x
  refine ⟨algebraMap R (maximalIdeal R).ResidueField r, ?_⟩
  rw [residueFieldMapFib, Ideal.ResidueField.map_algebraMap, ← sub_eq_zero, ← map_sub,
    Ideal.algebraMap_residueField_eq_zero]
  simpa using (maximalIdeal Rh).neg_mem hr

/-- **The residue datum of Tag 08HR is not data when the residue extension is trivial.** Let `S`
be a local ring, `A` an `R`-algebra and `q` a prime of `A` lying over `p = R ∩ 𝔪 S` such that
`A = R + q`, i.e. every element of `A` agrees modulo `q` with one coming from `R`. Then *every*
`R`-algebra map `f : A → S` carrying `q` into `𝔪 S` induces the prescribed `κ(p)`-algebra map
`τ : κ(q) → κ(S)` on residue fields, so the second of 08HR's two conditions on `f` follows from
the first. Indeed `τ ∘ (A → κ(q))` and `residue S ∘ f` both kill `q` and agree on the image of
`R`, by `hτ`; and modulo `q` that is all of `A`. -/
private theorem inducesResidueMap_of_le_comap {R : Type u} {A : Type v} {S : Type w} [CommRing R]
    [CommRing A] [CommRing S] [IsLocalRing S] [Algebra R A] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime] (hpq : p = q.comap (algebraMap R A))
    {τ : q.ResidueField →+* ResidueField S}
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp)
    (hgen : ∀ x : A, ∃ r : R, x - algebraMap R A r ∈ q)
    (f : A →ₐ[R] S) (hf : q ≤ (maximalIdeal S).comap (f : A →+* S)) :
    InducesResidueMap q (f : A →+* S) τ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨r, hr⟩ := hgen x
  have hbase : τ (algebraMap A q.ResidueField (algebraMap R A r))
      = residue S (algebraMap R S r) := by
    rw [show algebraMap A q.ResidueField (algebraMap R A r)
        = residueFieldMapFib p q hpq (algebraMap R p.ResidueField r) from
      (Ideal.ResidueField.map_algebraMap ..).symm, ← RingHom.comp_apply, hτ,
      residueFieldMapBase, Ideal.ResidueField.lift_algebraMap, RingHom.comp_apply]
  have hLzero : τ (algebraMap A q.ResidueField (x - algebraMap R A r)) = 0 := by
    rw [Ideal.algebraMap_residueField_eq_zero.mpr hr, map_zero]
  have hRzero : residue S (f (x - algebraMap R A r)) = 0 := (residue_eq_zero_iff _).mpr (hf hr)
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom]
  rw [show x = algebraMap R A r + (x - algebraMap R A r) by ring, map_add, map_add, hLzero,
    map_add, map_add, hRzero, add_zero, add_zero, hbase, f.commutes r]

open IsLocalRing in
/-- An `R`-algebra map between local rings is local exactly when it pulls the maximal ideal back
to the maximal ideal. -/
private theorem isLocalHom_algHom_iff {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R]
    [CommRing Rh] [CommRing Sh] [IsLocalRing Rh] [IsLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    (f : Rh →ₐ[R] Sh) :
    IsLocalHom f ↔ maximalIdeal Rh = (maximalIdeal Sh).comap (f : Rh →+* Sh) := by
  rw [Ideal.comap_coe]; exact isLocalHom_iff_maximalIdeal_eq_comap f

open IsLocalRing in
/-- The residue datum that Tag 08HR takes as input, in the case where `R → Rh` is surjective on
residue fields: the inverse of the resulting isomorphism `κ(𝔪 R) → κ(𝔪 Rh)`, followed by the
canonical map `κ(𝔪 R) → κ(Sh)`. -/
private noncomputable def residueDatum
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R] [IsLocalRing Rh] [IsLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    (maximalIdeal Rh).ResidueField →+* ResidueField Sh :=
  (residueFieldMapBase (maximalIdeal R) (maximalIdeal_comap (algebraMap R Sh)).symm).comp
    (RingEquiv.ofBijective _ (bijective_residueFieldMapFib
        (maximalIdeal_comap (algebraMap R Rh)).symm
        (DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap
          (algebraMap R Rh) hres))).symm.toRingHom

open IsLocalRing in
/-- `residueDatum` is a `κ(𝔪 R)`-algebra map, which is 08HR's hypothesis on its residue datum. -/
private theorem residueDatum_spec
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R] [IsLocalRing Rh] [IsLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    (residueDatum (Sh := Sh) hres).comp (residueFieldMapFib (maximalIdeal R) (maximalIdeal Rh)
        (maximalIdeal_comap (algebraMap R Rh)).symm)
      = residueFieldMapBase (maximalIdeal R) (maximalIdeal_comap (algebraMap R Sh)).symm := by
  refine RingHom.ext fun x => ?_
  simp only [residueDatum, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  congr 1
  exact (RingEquiv.ofBijective _ (bijective_residueFieldMapFib
    (maximalIdeal_comap (algebraMap R Rh)).symm
    (DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap
      (algebraMap R Rh) hres))).symm_apply_apply x

open IsLocalRing in
/-- Tag 08HR's lift at the forced residue datum. -/
private noncomputable def map
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R] [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    Rh →ₐ[R] Sh :=
  DCAG.Henselian.EtaleLifting.algHom hind (maximalIdeal R) (maximalIdeal_comap (algebraMap R
    Sh)).symm
    (maximalIdeal Rh) (maximalIdeal_comap (algebraMap R Rh)).symm (residueDatum hres)
    (residueDatum_spec hres)

open IsLocalRing in
/-- `map` is a local ring map: 08HR's condition `𝔪 Rh = f⁻¹(𝔪 Sh)` *is* locality. -/
@[sga "4 VIII 4.1" "partial"]
private theorem isLocalHom_map
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R] [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    IsLocalHom (map (Sh := Sh) hind hres) :=
  (isLocalHom_algHom_iff _).mpr
    (DCAG.Henselian.EtaleLifting.comap_maximalIdeal_algHom hind (maximalIdeal R)
      (maximalIdeal_comap (algebraMap R Sh)).symm (maximalIdeal Rh)
      (maximalIdeal_comap (algebraMap R Rh)).symm (residueDatum hres) (residueDatum_spec hres))

open IsLocalRing in
/-- `map` is the only local `R`-algebra map `Rh → Sh`: a local map induces `residueDatum` rather
than being assumed to, so 08HR's uniqueness applies to it. -/
@[sga "4 VIII 4.1" "partial"]
private theorem map_unique
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R] [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh)))
    (f : Rh →ₐ[R] Sh) (hf : IsLocalHom f) :
    f = map hind hres := by
  have hf' := (isLocalHom_algHom_iff f).mp hf
  exact DCAG.Henselian.EtaleLifting.algHom_unique hind (maximalIdeal R)
    (maximalIdeal_comap (algebraMap R Sh)).symm (maximalIdeal Rh)
    (maximalIdeal_comap (algebraMap R Rh)).symm (residueDatum hres) (residueDatum_spec hres) f
    ⟨hf', inducesResidueMap_of_le_comap _ (maximalIdeal_comap (algebraMap R Sh)).symm _
      (maximalIdeal_comap (algebraMap R Rh)).symm (residueDatum_spec hres)
      (DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap
        (algebraMap R Rh) hres) f hf'.le⟩

end DCAG.Henselian.HenselizationUnique

@[expose] public section

open IsLocalRing in
/-- **The map given by the universal property of the henselization** (Stacks 04GS). Let
`(R, 𝔪, κ)` be a local ring, let `Rh` be a local `R`-algebra with `R → Rh` local which is a
filtered colimit of étale `R`-algebras and has residue field `κ`, and let `Sh` be a henselian
local ring with `R → Sh` local. This is the `R`-algebra map `Rh → Sh` that is a local ring map,
unique as such by `indEtaleAlgHom_unique`. Applied to the henselizations `Rh = R^h` and
`Sh = S^h` of a local map of local rings `R → S`, it is the local ring map `R^h → S^h` over
`R → S` that makes the henselization a functor. -/
@[stacks 04GS "The map of the universal property of `R^h`: the target is an arbitrary henselian
local ring `Sh` with `R → Sh` local, since the source's `S` enters only through the composite
`R → S → S^h`. Of the henselization `R → Rh` only the two items of Lemma 04GN that the proof uses
are assumed — ind-étale, `(CommAlgCat.etale R).ind`, and surjectivity on residue fields. The
commutative square is the `R`-algebra structure of the map. `isLocalHom_indEtaleAlgHom` and
`indEtaleAlgHom_unique` are its defining property and its uniqueness.", no_expose]
noncomputable def HenselianLocalRing.indEtaleAlgHom
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R]
    [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    Rh →ₐ[R] Sh :=
  DCAG.Henselian.HenselizationUnique.map hind hres

open IsLocalRing in
/-- `HenselianLocalRing.indEtaleAlgHom` is a local ring map. -/
@[stacks 04GS "the defining property of `indEtaleAlgHom`"]
public theorem HenselianLocalRing.isLocalHom_indEtaleAlgHom
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R]
    [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh))) :
    IsLocalHom (HenselianLocalRing.indEtaleAlgHom (Sh := Sh) hind hres) :=
  DCAG.Henselian.HenselizationUnique.isLocalHom_map hind hres

open IsLocalRing in
/-- `HenselianLocalRing.indEtaleAlgHom` is the only local `R`-algebra map `Rh → Sh`. -/
@[stacks 04GS "uniqueness of `indEtaleAlgHom`"]
public theorem HenselianLocalRing.indEtaleAlgHom_unique
    {R : Type u} {Rh : Type v} {Sh : Type w} [CommRing R] [CommRing Rh] [CommRing Sh]
    [IsLocalRing R]
    [IsLocalRing Rh] [HenselianLocalRing Sh] [Algebra R Rh] [Algebra R Sh]
    [IsLocalHom (algebraMap R Rh)] [IsLocalHom (algebraMap R Sh)]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rh)))
    (hres : Function.Surjective (ResidueField.map (algebraMap R Rh)))
    (f : Rh →ₐ[R] Sh) (hf : IsLocalHom f) :
    f = HenselianLocalRing.indEtaleAlgHom hind hres :=
  DCAG.Henselian.HenselizationUnique.map_unique hind hres f hf

end

end

@[expose] public section
-- Conventions:
-- * "Local ring map" is `IsLocalHom`.
-- * "Henselian" is `HenselianLocalRing`.
-- * "Étale" is `Algebra.Etale R A`.
-- * "Lying over `𝔪_R`" is `Ideal.LiesOver q (IsLocalRing.maximalIdeal R)`,
--   i.e. `IsLocalRing.maximalIdeal R = q.comap (algebraMap R A)`.
-- * `κ(𝔮)` is `Ideal.ResidueField q`, the residue field of the localization
--   `A_𝔮`; `R/𝔪_R` is `Ideal.ResidueField (IsLocalRing.maximalIdeal R)`.
-- * The canonical map `R/𝔪_R → κ(𝔮)` induced by `R → A` is
--   `Ideal.ResidueField.map (IsLocalRing.maximalIdeal R) q (algebraMap R A) _`.
--   The residue field condition `R/𝔪_R ≅ κ(𝔮)` is its bijectivity.

open IsLocalRing

end
