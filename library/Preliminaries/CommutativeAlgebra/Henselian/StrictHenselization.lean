/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization.lean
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
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Functoriality of the strict henselization

Let `Rsh` be a local `R`-algebra that is a filtered colimit of étale `R`-algebras, `Ssh` a henselian
local `R`-algebra, and `φ` a map from the residue field of `Rsh` to that of `Ssh`, compatible with
`R`.

## Main definitions

* `HenselianLocalRing.indEtaleAlgHomOfResidue`: the `R`-algebra map `Rsh → Ssh` that induces `φ`.

## Main results

* `HenselianLocalRing.comp_residue_indEtaleAlgHomOfResidue`: it induces `φ` on residue fields.
* `HenselianLocalRing.isLocalHom_indEtaleAlgHomOfResidue`: it is a local homomorphism.
* `HenselianLocalRing.indEtaleAlgHomOfResidue_unique`: it is the only local `R`-algebra map that
  induces `φ`.

## References

* [Stacks Project, Tag 04GP](https://stacks.math.columbia.edu/tag/04GP)
* [Stacks Project, Tag 04GU](https://stacks.math.columbia.edu/tag/04GU)
* [Stacks Project, Tag 08HR](https://stacks.math.columbia.edu/tag/08HR)
-/

@[expose] public section

universe u v w

namespace DCAG.StrictHenselization.Functoriality

open CategoryTheory IsLocalRing DCAG.Henselian.EtaleLifting

section

variable {R : Type u} {A : Type v} {S : Type w} {K : Type*}
  [CommRing R] [CommRing A] [CommRing S] [Field K]
  [IsLocalRing A] [IsLocalRing S] [Algebra R A] [Algebra R S]

/-- A ring map between local rings is local exactly when it pulls the maximal ideal back to the
maximal ideal. -/
private theorem isLocalHom_iff_maximalIdeal_eq_comap {F : Type*} [FunLike F A S]
    [RingHomClass F A S] (f : F) :
    IsLocalHom f ↔ maximalIdeal A = (maximalIdeal S).comap f := by
  simp only [Ideal.ext_iff, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
  exact ⟨fun hf a => ⟨fun hu => hu.map f, hf.map_nonunit a⟩, fun h => ⟨fun a ha => (h a).2 ha⟩⟩

/-- **Where injectivity of `φ` enters.** If the residue fields of two local `R`-algebras are
related by a ring map `φ` compatible with the two structure maps, then the two maximal ideals
contract to the same prime of `R`: the image of `x : R` in `κ(S)` is `φ` of its image in `κ(A)`,
and `φ`, a map of fields, vanishes only at `0`. Neither structure map is assumed local, and `R`
is not assumed local. -/
private theorem comap_maximalIdeal_eq_of_comp_residue_eq (φ : ResidueField A →+* ResidueField S)
    (hφ : φ.comp ((residue A).comp (algebraMap R A)) = (residue S).comp (algebraMap R S)) :
    (maximalIdeal S).comap (algebraMap R S) = (maximalIdeal A).comap (algebraMap R A) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, ← residue_eq_zero_iff, ← residue_eq_zero_iff,
    ← show φ (residue A (algebraMap R A x)) = residue S (algebraMap R S x) from
      RingHom.congr_fun hφ x,
    map_eq_zero_iff φ φ.injective]

/-- **The residue datum of Tag 08HR at the maximal ideal, as a map of residue fields.** `κ(𝔪 A)`
is the fraction field of `A ⧸ 𝔪 A = ResidueField A`, which is already a field, so a ring map `φ`
out of `ResidueField A` to a field factors through the canonical map `A → κ(𝔪 A)`; this is that
factorization. -/
private noncomputable def residueDatum (φ : ResidueField A →+* K) :
    (maximalIdeal A).ResidueField →+* K :=
  Ideal.ResidueField.lift (maximalIdeal A) (φ.comp (residue A))
    (fun a ha => by
      rw [RingHom.mem_ker, RingHom.comp_apply, (residue_eq_zero_iff a).mpr ha, map_zero])
    (fun r hr => by
      simp only [Submonoid.mem_comap, RingHom.comp_apply, IsUnit.mem_submonoid_iff]
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mpr
        ((residue_ne_zero_iff_isUnit r).mpr (notMem_maximalIdeal.mp hr))))

/-- `residueDatum φ` composed with the canonical map `A → κ(𝔪 A)` is `φ` composed with the
residue map of `A`. -/
private theorem residueDatum_spec (φ : ResidueField A →+* K) :
    (residueDatum φ).comp (algebraMap A (maximalIdeal A).ResidueField) = φ.comp (residue A) :=
  RingHom.ext fun x => by
    simp only [residueDatum, RingHom.comp_apply, Ideal.ResidueField.lift_algebraMap]

/-- An `R`-algebra map between local rings is local exactly when it pulls the maximal ideal back
to the maximal ideal. -/
private theorem isLocalHom_algHom_iff (f : A →ₐ[R] S) :
    IsLocalHom f ↔ maximalIdeal A = (maximalIdeal S).comap (f : A →+* S) := by
  rw [Ideal.comap_coe]; exact isLocalHom_iff_maximalIdeal_eq_comap f

/-- A factorization `τ` of `φ` through `A → κ(𝔪 A)` is a `κ(p)`-algebra map, for `p = R ∩ 𝔪 S`:
on the image of `R` in `κ(𝔪 A)` this is exactly the compatibility of `φ` with the two structure
maps. -/
private theorem comp_residueFieldMapFib_eq {φ : ResidueField A →+* ResidueField S}
    {τ : (maximalIdeal A).ResidueField →+* ResidueField S}
    (hτ : τ.comp (algebraMap A (maximalIdeal A).ResidueField) = φ.comp (residue A))
    (hφ : φ.comp ((residue A).comp (algebraMap R A)) = (residue S).comp (algebraMap R S)) :
    τ.comp (residueFieldMapFib (R := R) (A := A)
      ((maximalIdeal S).comap (algebraMap R S)) (maximalIdeal A)
        (comap_maximalIdeal_eq_of_comp_residue_eq φ hφ))
      = residueFieldMapBase ((maximalIdeal S).comap (algebraMap R S)) rfl := by
  refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun r => ?_)
  have hr : τ (algebraMap A (maximalIdeal A).ResidueField (algebraMap R A r))
      = residue S (algebraMap R S r) :=
    (RingHom.congr_fun hτ (algebraMap R A r)).trans (RingHom.congr_fun hφ r)
  simpa only [RingHom.coe_comp, Function.comp_apply, residueFieldMapFib,
    Ideal.ResidueField.map_algebraMap, residueFieldMapBase,
    Ideal.ResidueField.lift_algebraMap] using hr

/-- For a `τ` factoring `φ` through `A → κ(𝔪 A)`, Tag 08HR's residue condition on a ring map
`f : A → S` is the commuting square of residue fields prescribed by `φ`. -/
private theorem inducesResidueMap_iff_comp_residue_eq {φ : ResidueField A →+* ResidueField S}
    {τ : (maximalIdeal A).ResidueField →+* ResidueField S}
    (hτ : τ.comp (algebraMap A (maximalIdeal A).ResidueField) = φ.comp (residue A))
    (f : A →+* S) :
    InducesResidueMap (maximalIdeal A) f τ ↔ (residue S).comp f = φ.comp (residue A) := by
  rw [InducesResidueMap, hτ]
  exact eq_comm

end

section Map

variable {R : Type u} {Rsh : Type v} {Ssh : Type w} [CommRing R] [CommRing Rsh] [CommRing Ssh]
  [IsLocalRing Rsh] [HenselianLocalRing Ssh] [Algebra R Rsh] [Algebra R Ssh]
  (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
    (CommAlgCat.of R (ULift.{u} Rsh)))
  (φ : ResidueField Rsh →+* ResidueField Ssh)
  (hφ : φ.comp ((residue Rsh).comp (algebraMap R Rsh))
    = (residue Ssh).comp (algebraMap R Ssh))

/-- Tag 08HR's lift of `residueDatum φ` along the ind-étale `R`-algebra `Rsh`. -/
private noncomputable def map : Rsh →ₐ[R] Ssh :=
  DCAG.Henselian.EtaleLifting.algHom hind ((maximalIdeal Ssh).comap (algebraMap R Ssh)) rfl
    (maximalIdeal Rsh) (comap_maximalIdeal_eq_of_comp_residue_eq φ hφ) (residueDatum φ)
    (comp_residueFieldMapFib_eq (residueDatum_spec φ) hφ)

/-- `map` induces `φ` on residue fields. -/
private theorem comp_residue_map :
    (residue Ssh).comp (map hind φ hφ : Rsh →+* Ssh) = φ.comp (residue Rsh) :=
  (inducesResidueMap_iff_comp_residue_eq (residueDatum_spec φ) _).mp
    (DCAG.Henselian.EtaleLifting.inducesResidueMap_algHom hind _ rfl (maximalIdeal Rsh)
      (comap_maximalIdeal_eq_of_comp_residue_eq φ hφ) (residueDatum φ)
      (comp_residueFieldMapFib_eq (residueDatum_spec φ) hφ))

/-- `map` is a local ring map: 08HR's condition `𝔪 Rsh = f⁻¹(𝔪 Ssh)` *is* locality. -/
private theorem isLocalHom_map : IsLocalHom (map hind φ hφ) :=
  (isLocalHom_algHom_iff _).mpr
    (DCAG.Henselian.EtaleLifting.comap_maximalIdeal_algHom hind _ rfl (maximalIdeal Rsh)
      (comap_maximalIdeal_eq_of_comp_residue_eq φ hφ) (residueDatum φ)
      (comp_residueFieldMapFib_eq (residueDatum_spec φ) hφ))

/-- `map` is the only local `R`-algebra map `Rsh → Ssh` inducing `φ` on residue fields. -/
private theorem map_unique (f : Rsh →ₐ[R] Ssh) (hfloc : IsLocalHom f)
    (hf : (residue Ssh).comp (f : Rsh →+* Ssh) = φ.comp (residue Rsh)) :
    f = map hind φ hφ :=
  DCAG.Henselian.EtaleLifting.algHom_unique hind _ rfl (maximalIdeal Rsh)
    (comap_maximalIdeal_eq_of_comp_residue_eq φ hφ) (residueDatum φ)
    (comp_residueFieldMapFib_eq (residueDatum_spec φ) hφ) f
    ⟨(isLocalHom_algHom_iff f).mp hfloc,
      (inducesResidueMap_iff_comp_residue_eq (residueDatum_spec φ) (f : Rsh →+* Ssh)).mpr hf⟩

end Map

end DCAG.StrictHenselization.Functoriality

@[expose] public section

section

variable {R : Type u} {Rsh : Type v} {Ssh : Type w} [CommRing R] [CommRing Rsh] [CommRing Ssh]
  [IsLocalRing Rsh] [HenselianLocalRing Ssh] [Algebra R Rsh] [Algebra R Ssh]

open CategoryTheory IsLocalRing in
/-- **The map given by functoriality of the strict henselization** (Stacks 04GU). Let `R` be a
ring, let `Rsh` be a local `R`-algebra which is a filtered colimit of étale `R`-algebras, let
`Ssh` be a henselian local `R`-algebra, and let `φ : ResidueField Rsh →+* ResidueField Ssh` be
compatible with the residue maps of `R → Rsh` and `R → Ssh`. This is the `R`-algebra map
`f : Rsh → Ssh` inducing `φ` on residue fields; it is a local ring map, and is the only such map.
Applied to strict henselizations `Rsh = R^sh` and `Ssh = S^sh` of a local map of local rings
`R → S`, and to a map `φ : κ₁^sep → κ₂^sep` of separable algebraic closures over the residue field
map of `R → S`, it is the local ring map `R^sh → S^sh` over `R → S` inducing `φ`. -/
@[stacks 04GU "The map of the universal property: the target is an arbitrary
henselian local `R`-algebra `Ssh`, since the source's `S` enters only through the composite
`R → S → S^sh`, and of `R^sh` only locality and ind-étaleness — `(CommAlgCat.etale R).ind`, the
spelling of Lemma 04GP(3) — are used. The source's square of residue fields is `hφ`, stated at the
level of `R`; `R` local and both structure maps local are consequences of it, not hypotheses.
`isLocalHom_indEtaleAlgHomOfResidue`, `comp_residue_indEtaleAlgHomOfResidue` and
`indEtaleAlgHomOfResidue_unique` are its two properties and its uniqueness.", no_expose, ega "IV 18.8.8.1" "existence of A^hs->B", ega "IV 18.8.8"]
noncomputable def HenselianLocalRing.indEtaleAlgHomOfResidue
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rsh)))
    (φ : ResidueField Rsh →+* ResidueField Ssh)
    (hφ : φ.comp ((residue Rsh).comp (algebraMap R Rsh))
      = (residue Ssh).comp (algebraMap R Ssh)) :
    Rsh →ₐ[R] Ssh :=
  DCAG.StrictHenselization.Functoriality.map hind φ hφ

open CategoryTheory IsLocalRing in
/-- `HenselianLocalRing.indEtaleAlgHomOfResidue` induces `φ` on residue fields. -/
@[stacks 04GU "the defining property of `indEtaleAlgHomOfResidue`",
  ega "IV 18.8.8.1" "induces \\psi on residues", ega "IV 18.8.4" "partial"]
public theorem HenselianLocalRing.comp_residue_indEtaleAlgHomOfResidue
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rsh)))
    (φ : ResidueField Rsh →+* ResidueField Ssh)
    (hφ : φ.comp ((residue Rsh).comp (algebraMap R Rsh))
      = (residue Ssh).comp (algebraMap R Ssh)) :
    (residue Ssh).comp
        (HenselianLocalRing.indEtaleAlgHomOfResidue hind φ hφ : Rsh →+* Ssh)
      = φ.comp (residue Rsh) :=
  DCAG.StrictHenselization.Functoriality.comp_residue_map hind φ hφ

open CategoryTheory IsLocalRing in
/-- `HenselianLocalRing.indEtaleAlgHomOfResidue` is a local ring map. -/
@[stacks 04GU "`indEtaleAlgHomOfResidue` is local, which the source asserts",
  ega "IV 18.8.8.1" "locality of A^hs->B"]
public theorem HenselianLocalRing.isLocalHom_indEtaleAlgHomOfResidue
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rsh)))
    (φ : ResidueField Rsh →+* ResidueField Ssh)
    (hφ : φ.comp ((residue Rsh).comp (algebraMap R Rsh))
      = (residue Ssh).comp (algebraMap R Ssh)) :
    IsLocalHom (HenselianLocalRing.indEtaleAlgHomOfResidue hind φ hφ) :=
  DCAG.StrictHenselization.Functoriality.isLocalHom_map hind φ hφ

open CategoryTheory IsLocalRing in
/-- `HenselianLocalRing.indEtaleAlgHomOfResidue` is the only local `R`-algebra map `Rsh → Ssh`
inducing `φ` on residue fields. -/
@[stacks 04GU "uniqueness of `indEtaleAlgHomOfResidue`", ega "IV 18.8.8.1" "uniqueness of A^hs->B"]
public theorem HenselianLocalRing.indEtaleAlgHomOfResidue_unique
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} Rsh)))
    (φ : ResidueField Rsh →+* ResidueField Ssh)
    (hφ : φ.comp ((residue Rsh).comp (algebraMap R Rsh))
      = (residue Ssh).comp (algebraMap R Ssh))
    (f : Rsh →ₐ[R] Ssh) (hfloc : IsLocalHom f)
    (hf : (residue Ssh).comp (f : Rsh →+* Ssh) = φ.comp (residue Rsh)) :
    f = HenselianLocalRing.indEtaleAlgHomOfResidue hind φ hφ :=
  DCAG.StrictHenselization.Functoriality.map_unique hind φ hφ f hfloc hf

end

end

end

@[expose] public section
open IsLocalRing

universe u v w

end
