/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/PermanenceOfProperties/FlatnessAndReducedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
import Preliminaries.MoreOnAlgebra.Properties.PrincipalOpens.GeometricBranches
public import Preliminaries.CommutativeAlgebra.AdicCompletion.KerEval
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras

public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.LeadingTerm
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FGMaximalIdeal
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.FormalFibres.HenselizationShared
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCompletionComparison
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow

@[expose] public section

/-!
# Permanence under henselization: flatness, smoothness, and reducedness

Stacks Project, Chapter 15 "More on Algebra". The tags treated here are

07QM, 07QN, 06DH, 0ASE.

## Tag 07QM — Elementary properties of henselizations

The henselization and strict henselization of a local ring are faithfully flat, their maximal
ideals are generated by the maximal ideal of the original ring, and henselization does not change
quotients by powers of that ideal. The corresponding quotients of the strict henselization are
free modules, with compatible bases obtained by reducing one family of elements.

### Main definitions

No new definitions are introduced.

### Main results

* `faithfullyFlat_and_map_maximalIdeal_of_isHenselization`: flatness and the
  maximal-ideal equality for each henselization separately.
* `henselization_faithfullyFlat_and_quotient_basis`: the faithfully flatness,
  maximal-ideal, quotient, and freeness properties of henselizations.

### Implementation notes

Since henselizations are not primitive types in Mathlib, `Rh` and `Rsh` are characterized by the
ind-étale, henselian, local, and residue-field properties used by their universal properties. The
quotient isomorphism is expressed as bijectivity of its canonical ring homomorphism. Freeness on
the specified reductions is expressed by a basis whose value at each index is that reduction.

Flatness and the maximal-ideal equalities follow from the ind-étale presentations. The quotient
isomorphisms and compatible bases follow by lifting modulo nilpotent ideals in the flat
quotients; the required lifting helpers are private to this module.

### References

* [Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)

## Tag 07QN — Formal smoothness of henselizations

The henselization and strict henselization of a local ring are formally étale over the
appropriate preceding rings. They are consequently formally smooth when their targets carry
their maximal-ideal-adic topologies and their sources carry the discrete topologies.

### Main definitions

Henselizations and strict henselizations are expressed by
`IsLocalRing.IsHenselization`.

### Main results

* `henselization_formallyEtale_and_isFormallySmooth`: the three maps in the tower from
  a local ring to its henselization and strict henselization are formally étale and formally
  smooth for the indicated adic topologies.

### Implementation notes

The source's rings `R^h` and `R^{sh}` are represented by arbitrary rings satisfying the
corresponding henselization predicates. The local `R^h`-algebra structure on `R^{sh}` identifies
the canonical middle map. Each topological formal-smoothness assertion installs the discrete
topology on its source and the adic topology defined by the maximal ideal of its target.

### References

* [StacksProject 07QN](https://stacks.math.columbia.edu/tag/07QN)

## Tag 06DH — Reducedness of henselizations

A local ring is reduced if and only if its henselization is reduced, and if and only if any
strict henselization associated to a separable closure of its residue field is reduced.

### Main definitions

Henselizations and strict henselizations are expressed by
`IsLocalRing.IsHenselization`.

### Implementation notes

The strict henselization is represented as a henselization whose prescribed residue field is a
separable closure of the residue field of the base local ring. This avoids choosing particular
models for either henselization.

### References

* [Stacks Project, Tag 06DH](https://stacks.math.columbia.edu/tag/06DH)

## Tag 0ASE — Nilradicals of henselizations

For a local ring, extension of its nilradical to a henselization or a strict henselization is
the nilradical of that ring.

### Main definitions

There are no new definitions.

### Implementation notes

Henselizations and strict henselizations are represented by arbitrary models satisfying
`IsLocalRing.IsHenselization`; the residue field prescribed for the strict henselization is a
separable closure of the residue field of the base ring.

### References

* [Stacks Project, Tag 0ASE](https://stacks.math.columbia.edu/tag/0ASE)
-/

/-! ### Stacks Tag 07QM -/

section

@[expose] public section

open CategoryTheory IsLocalRing

section

universe u v w

private theorem basis_of_flat_nilpotent_idealMap {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I : Ideal A) (hI : IsNilpotent I) {ι : Type w} (x : ι → B)
    (b : Module.Basis ι (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
    (hb : ∀ i, b i = Ideal.Quotient.mk _ (x i)) :
    ∃ b' : Module.Basis ι A B, ∀ i, b' i = x i := by
  let E : (B ⧸ I • (⊤ : Submodule A B)) ≃ₗ[A]
      (B ⧸ I.map (algebraMap A B)) :=
    (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)) ≪≫ₗ
      (Submodule.Quotient.restrictScalarsEquiv A (I.map (algebraMap A B)))
  let E' : (B ⧸ I • (⊤ : Submodule A B)) ≃ₗ[A ⧸ I]
      (B ⧸ I.map (algebraMap A B)) :=
    { E.toAddEquiv with
      map_smul' := by
        intro a y
        induction a using Quotient.inductionOn with
        | _ a =>
          induction y using Submodule.Quotient.induction_on with
          | _ y => rfl }
  let b' := b.map E'.symm
  have hb' (i : ι) : b' i = (I • (⊤ : Submodule A B)).mkQ (x i) := by
    apply E'.injective
    calc
      E' (b' i) = b i := by simp [b']
      _ = Ideal.Quotient.mk _ (x i) := hb i
      _ = E' ((I • (⊤ : Submodule A B)).mkQ (x i)) := rfl
  have hfun : (I • (⊤ : Submodule A B)).mkQ ∘ x = b' :=
    funext fun i => (hb' i).symm
  have hbase :=
    (Module.Flat.linearIndependent_and_span_eq_top_mkQ_comp_iff_of_isNilpotent I hI x).mp
      (hfun ▸ ⟨b'.linearIndependent, b'.span_eq⟩)
  refine ⟨Module.Basis.mk hbase.1 hbase.2.ge, fun i => ?_⟩
  exact Module.Basis.mk_apply ..

private theorem basis_quotient_of_flat_of_nilpotent {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I J : Ideal A) (hIJ : I ≤ J)
    (hnil : IsNilpotent (J.map (Ideal.Quotient.mk I)))
    {ι : Type w} (x : ι → B)
    (b : Module.Basis ι (A ⧸ J) (B ⧸ J.map (algebraMap A B)))
    (hb : ∀ i, b i = Ideal.Quotient.mk _ (x i)) :
    let : Algebra (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    ∃ b' : Module.Basis ι (A ⧸ I) (B ⧸ I.map (algebraMap A B)),
      ∀ i, b' i = Ideal.Quotient.mk _ (x i) := by
  let f := algebraMap A B
  let IA := J.map (Ideal.Quotient.mk I)
  let JB := J.map f
  let IB := IA.map (algebraMap (A ⧸ I) (B ⧸ I.map f))
  let : Algebra (A ⧸ I) (B ⧸ I.map f) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Module.Flat (A ⧸ I) (B ⧸ I.map f) := flat_quotient_map I
  let : Algebra ((A ⧸ I) ⧸ IA) ((B ⧸ I.map f) ⧸ IB) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Algebra (A ⧸ J) (B ⧸ JB) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hIB : IB = JB.map (Ideal.Quotient.mk (I.map f)) := by
    simp only [IB, IA, JB, Ideal.map_map]
    exact congrArg (fun g : A →+* (B ⧸ I.map f) => J.map g)
      (Ideal.quotientMap_comp_mk Ideal.le_comap_map)
  let eA : (A ⧸ I) ⧸ IA ≃+* A ⧸ J := DoubleQuot.quotQuotEquivQuotOfLE hIJ
  let eB : (B ⧸ I.map f) ⧸ IB ≃+* B ⧸ JB :=
    (Ideal.quotEquivOfEq hIB).trans
      (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hIJ))
  let : Module (A ⧸ J) ((B ⧸ I.map f) ⧸ IB) :=
    Module.compHom _ eA.symm.toRingHom
  let eBl : ((B ⧸ I.map f) ⧸ IB) ≃ₗ[A ⧸ J] B ⧸ JB :=
    { eB.toAddEquiv with
      map_smul' := by
        intro a y
        induction a using Quotient.inductionOn with
        | _ a =>
          induction y using Quotient.inductionOn with
          | _ y =>
            induction y using Quotient.inductionOn with
            | _ y =>
              rfl }
  let b' : Module.Basis ι ((A ⧸ I) ⧸ IA) ((B ⧸ I.map f) ⧸ IB) :=
    (b.map eBl.symm).mapCoeffs eA.symm (by intro c y; rfl)
  have hb' (i : ι) : b' i = Ideal.Quotient.mk IB
      (Ideal.Quotient.mk (I.map f) (x i)) := by
    apply eBl.injective
    have hcoeff : b' i = (b.map eBl.symm) i :=
      Module.Basis.mapCoeffs_apply (b.map eBl.symm) eA.symm
        (by intro c y; rfl) i
    calc
      eBl (b' i) = b i := by
        rw [hcoeff, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
      _ = Ideal.Quotient.mk JB (x i) := hb i
      _ = eBl (Ideal.Quotient.mk IB
          (Ideal.Quotient.mk (I.map f) (x i))) := by
            change _ = eB (Ideal.Quotient.mk IB
              (Ideal.Quotient.mk (I.map f) (x i)))
            change _ = (DoubleQuot.quotQuotEquivQuotOfLE
              (Ideal.map_mono hIJ))
                ((Ideal.quotEquivOfEq hIB)
                  (Ideal.Quotient.mk IB (Ideal.Quotient.mk (I.map f) (x i))))
            rw [Ideal.quotEquivOfEq_mk]
            change (Ideal.Quotient.mk JB) (x i) =
              (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hIJ))
                (DoubleQuot.quotQuotMk (I.map f) JB (x i))
            exact (DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk (x i)
              (Ideal.map_mono hIJ)).symm
  exact basis_of_flat_nilpotent_idealMap IA hnil
    (fun i => Ideal.Quotient.mk (I.map f) (x i)) b' hb'

end

/-- **Stacks 07QM.** Let `Rh` and `Rsh` be respectively a henselization and a strict
henselization of a local ring `R`, with residue field of `Rsh` identified with a separable
closure `κsep` of the residue field of `R`. Then `R → Rh → Rsh` is faithfully flat, the maximal
ideals are generated by those below them, reduction modulo every power of the maximal ideal is
unchanged by henselization, and the corresponding reduction of `Rsh` has a basis obtained by
reducing one fixed family of elements of `Rsh`. -/
@[stacks 07QM "The identification `_hRsh_res` of `ResidueField Rsh` with `κsep` is carried, for
faithfulness to the source statement, but is not needed by the proof: the basis comes from
ind-étaleness of `R → Rsh` together with `[IsSepClosed (ResidueField Rsh)]`. Hence the leading
underscore on that binder."]
public theorem henselization_faithfullyFlat_and_quotient_basis.{u, v, w, t}
    {R : Type u} {Rh : Type w} {Rsh : Type t} {κsep : Type v}
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [Algebra R Rh] [HenselianLocalRing Rh]
    [IsLocalHom (algebraMap R Rh)]
    [CommRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [HenselianLocalRing Rsh]
    [IsLocalHom (algebraMap Rh Rsh)]
    [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep] [IsSepClosed (ResidueField Rsh)]
    (hRh_ind : (CommAlgCat.etale.{w} R).ind.{w} (CommAlgCat.of R Rh))
    (hRh_res : Function.Bijective (ResidueField.map (algebraMap R Rh)))
    (hRsh_ind : (CommAlgCat.etale.{t} R).ind.{t} (CommAlgCat.of R Rsh))
    (_hRsh_res : ∃ e : κsep ≃+* ResidueField Rsh, ∀ x : R,
      e (algebraMap (ResidueField R) κsep (residue R x)) =
        residue Rsh (algebraMap R Rsh x)) :
    Module.FaithfullyFlat R Rh ∧
      Module.FaithfullyFlat Rh Rsh ∧
      (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh ∧
      (maximalIdeal R).map (algebraMap R Rsh) = maximalIdeal Rsh ∧
      (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh ∧
      (∀ n : ℕ, Function.Bijective
        (Ideal.quotientMap ((maximalIdeal R ^ n).map (algebraMap R Rh))
          (algebraMap R Rh) Ideal.le_comap_map)) ∧
      ∃ (ι : Type t) (x : ι → Rsh), ∀ n : ℕ,
        letI : Algebra (R ⧸ maximalIdeal R ^ n)
            (Rsh ⧸ (maximalIdeal R ^ n).map (algebraMap R Rsh)) :=
          Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
        ∃ b : Module.Basis ι (R ⧸ maximalIdeal R ^ n)
            (Rsh ⧸ (maximalIdeal R ^ n).map (algebraMap R Rsh)),
          ∀ i, b i = Ideal.Quotient.mk _ (x i) := by
  have hRh_flat : Module.Flat R Rh := CommAlgCat.flat_of_ind_etale hRh_ind
  have hRsh_flat : Module.Flat R Rsh := CommAlgCat.flat_of_ind_etale hRsh_ind
  have : IsLocalHom (algebraMap R Rsh) := by
    rw [IsScalarTower.algebraMap_eq R Rh Rsh]
    exact RingHom.isLocalHom_comp _ _
  have hRh_max : (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh :=
    CommAlgCat.map_maximalIdeal_of_ind_etale hRh_ind
  have hRsh_max : (maximalIdeal R).map (algebraMap R Rsh) = maximalIdeal Rsh :=
    CommAlgCat.map_maximalIdeal_of_ind_etale hRsh_ind
  have hRhRsh_max : (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh := by
    rw [← hRh_max, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rh Rsh, hRsh_max]
  have : Module.Flat Rh Rsh := CommAlgCat.flat_of_ind_etale_restrictScalars hRh_ind
  refine ⟨Module.FaithfullyFlat.of_flat_of_isLocalHom,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, hRh_max, hRsh_max, hRhRsh_max, ?_, ?_⟩
  · intro n
    have hqres : Function.Bijective
        (Ideal.quotientMap ((maximalIdeal R).map (algebraMap R Rh))
          (algebraMap R Rh) Ideal.le_comap_map) := by
      let e : (Rh ⧸ (maximalIdeal R).map (algebraMap R Rh)) ≃+* ResidueField Rh :=
        Ideal.quotEquivOfEq hRh_max
      have hc (x : ResidueField R) :
          e ((Ideal.quotientMap ((maximalIdeal R).map (algebraMap R Rh))
            (algebraMap R Rh) Ideal.le_comap_map) x) =
            ResidueField.map (algebraMap R Rh) x := by
        induction x using Quotient.inductionOn with
        | _ x => rfl
      exact ⟨fun x y hxy => hRh_res.1 ((hc x).symm.trans ((congrArg e hxy).trans (hc y))),
        fun y => (hRh_res.2 (e y)).imp fun x hx => e.injective ((hc x).trans hx)⟩
    exact quotientMap_pow_bijective_of_flat (maximalIdeal R) hqres n
  · classical
    let m := maximalIdeal R
    let ms := m.map (algebraMap R Rsh)
    let : Algebra (R ⧸ m) (Rsh ⧸ ms) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    let b₀ := Module.Basis.ofVectorSpace (R ⧸ m) (Rsh ⧸ ms)
    let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) (Rsh ⧸ ms)
    choose x hx using fun i : ι =>
      (Ideal.Quotient.mk_surjective (b₀ i))
    refine ⟨ι, x, ?_⟩
    intro n
    rcases n with _ | n
    · have : Subsingleton (R ⧸ m ^ 0) :=
        Ideal.Quotient.subsingleton_iff.mpr (by simp)
      have : Subsingleton (Rsh ⧸ (m ^ 0).map (algebraMap R Rsh)) :=
        Ideal.Quotient.subsingleton_iff.mpr (by simp [Ideal.map_top])
      let : Algebra (R ⧸ m ^ 0)
          (Rsh ⧸ (m ^ 0).map (algebraMap R Rsh)) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      exact ⟨default, fun i => Subsingleton.elim _ _⟩
    · let I := m ^ (n + 1)
      have hIJ : I ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero n)
      have hnil : IsNilpotent (m.map (Ideal.Quotient.mk I)) :=
        ⟨n + 1, by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self I⟩
      exact basis_quotient_of_flat_of_nilpotent I m hIJ hnil x b₀ fun i => (hx i).symm

end

/-! ### Stacks Tag 07QN -/

section

section

@[expose] public section

universe u v

open CategoryTheory Limits IsLocalRing

private theorem formallyEtale_of_ind_etale (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (h : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R S)) :
    Algebra.FormallyEtale R S := by
  obtain ⟨J, _, _, pres, het⟩ := h
  rw [Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth]
  constructor
  · rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro B _ _ I hI g₁ g₂ hg
    have heq : CommAlgCat.ofHom g₁ = CommAlgCat.ofHom g₂ := by
      apply pres.isColimit.hom_ext
      intro i
      apply CommAlgCat.hom_ext
      apply Algebra.FormallyUnramified.lift_unique I ⟨2, by rw [hI]; rfl⟩
      exact congrArg (fun q => q.comp (pres.ι.app i).hom) hg
    exact congrArg CommAlgCat.Hom.hom heq
  · rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro B _ _ I hI g
    have hnil : IsNilpotent I := ⟨2, by rw [hI]; rfl⟩
    have hfe (i : J) : Algebra.FormallyEtale R (pres.diag.obj i) :=
      (Algebra.formallyEtale_iff_etale R _ (het i).2).2 (het i)
    have hfs (i : J) : Algebra.FormallySmooth R (pres.diag.obj i) :=
      let _ := hfe i
      inferInstance
    choose f hf using fun i => by
      let : Algebra.FormallySmooth R (pres.diag.obj i) := hfs i
      exact Algebra.FormallySmooth.exists_lift I hnil (g.comp (pres.ι.app i).hom)
    let c : Cocone pres.diag :=
      { pt := CommAlgCat.of R B
        ι :=
          { app := fun i => CommAlgCat.ofHom (f i)
            naturality := by
              intro i j φ
              apply CommAlgCat.hom_ext
              simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, Functor.const_obj_obj,
                Functor.const_obj_map, CommAlgCat.hom_id]
              apply Algebra.FormallyUnramified.lift_unique (A := pres.diag.obj i) I hnil
              simp only [AlgHom.id_comp]
              rw [← AlgHom.comp_assoc, hf j, hf i, AlgHom.comp_assoc]
              exact congrArg (fun q => g.comp q)
                (congrArg CommAlgCat.Hom.hom (pres.ι.naturality φ)) } }
    refine ⟨(pres.isColimit.desc c).hom, ?_⟩
    have heq : CommAlgCat.ofHom ((Ideal.Quotient.mkₐ R I).comp (pres.isColimit.desc c).hom) =
        CommAlgCat.ofHom g := by
      apply pres.isColimit.hom_ext
      intro i
      apply CommAlgCat.hom_ext
      simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom]
      have hd : (pres.isColimit.desc c).hom.comp (pres.ι.app i).hom = f i :=
        congrArg CommAlgCat.Hom.hom (pres.isColimit.fac c i)
      rw [AlgHom.comp_assoc, hd, hf i]
    exact congrArg CommAlgCat.Hom.hom heq

/-- A formally étale map to a local ring is formally smooth for the discrete topology on the source
and the maximal-ideal-adic topology on the target. -/
private theorem isFormallySmooth_adic_of_formallyEtale (A B : Type u) [CommRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] (h : Algebra.FormallyEtale A B) :
    letI : TopologicalSpace A := ⊥
    letI : DiscreteTopology A := ⟨rfl⟩
    letI := (maximalIdeal B).adicTopology
    letI : IsTopologicalRing B := (maximalIdeal B).ringFilterBasis.isTopologicalRing
    letI : IsLinearTopology B B := (maximalIdeal B).isLinearTopology
    IsFormallySmooth (algebraMap A B) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let := (maximalIdeal B).adicTopology
  let : IsTopologicalRing B := (maximalIdeal B).ringFilterBasis.isTopologicalRing
  let : IsLinearTopology B B := (maximalIdeal B).isLinearTopology
  change IsFormallySmooth (algebraMap A B)
  apply (isFormallySmooth_of_formallySmooth_and_isAdic_and_iff_discrete _).1
  · exact ⟨maximalIdeal B, rfl⟩
  · exact RingHom.FormallySmooth.toAlgebra <|
      RingHom.formallySmooth_algebraMap.mpr
        (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp h).2
  · fun_prop

/-- The maps from a local ring to its henselization, from its henselization to its strict
henselization, and from the original ring to its strict henselization are formally étale. With
the discrete topology on each source, they are formally smooth for the adic topology defined by
the maximal ideal of the corresponding target. -/
@[stacks 07QN]
public theorem henselization_formallyEtale_and_isFormallySmooth
    (R Rh Rsh : Type u)
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh]
    (κsep : Type v)
    [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh]
    [IsHenselization R κsep Rsh]
    [IsLocalHom (algebraMap Rh Rsh)] :
    Algebra.FormallyEtale R Rh ∧
      Algebra.FormallyEtale Rh Rsh ∧
      Algebra.FormallyEtale R Rsh ∧
      (letI : TopologicalSpace R := ⊥
       letI : DiscreteTopology R := ⟨rfl⟩
       letI := (maximalIdeal Rh).adicTopology
       letI : IsTopologicalRing Rh := (maximalIdeal Rh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rh Rh := (maximalIdeal Rh).isLinearTopology
       IsFormallySmooth (algebraMap R Rh)) ∧
      (letI : TopologicalSpace Rh := ⊥
       letI : DiscreteTopology Rh := ⟨rfl⟩
       letI := (maximalIdeal Rsh).adicTopology
       letI : IsTopologicalRing Rsh := (maximalIdeal Rsh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rsh Rsh := (maximalIdeal Rsh).isLinearTopology
       IsFormallySmooth (algebraMap Rh Rsh)) ∧
      (letI : TopologicalSpace R := ⊥
       letI : DiscreteTopology R := ⟨rfl⟩
       letI := (maximalIdeal Rsh).adicTopology
       letI : IsTopologicalRing Rsh := (maximalIdeal Rsh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rsh Rsh := (maximalIdeal Rsh).isLinearTopology
       IsFormallySmooth (algebraMap R Rsh)) := by
  have hRh : Algebra.FormallyEtale R Rh :=
    formallyEtale_of_ind_etale R Rh
      (IsHenselization.ind_etale_of_universe_le (R := R) (L := ResidueField R))
  have hRsh : Algebra.FormallyEtale R Rsh :=
    formallyEtale_of_ind_etale R Rsh (IsHenselization.ind_etale_of_universe_le (R := R) (L := κsep))
  have hmid : Algebra.FormallyEtale Rh Rsh :=
    Algebra.FormallyEtale.of_restrictScalars (R := R) (A := Rh) (B := Rsh)
  exact ⟨hRh, hmid, hRsh, isFormallySmooth_adic_of_formallyEtale R Rh hRh,
    isFormallySmooth_adic_of_formallyEtale Rh Rsh hmid,
    isFormallySmooth_adic_of_formallyEtale R Rsh hRsh⟩

end

end

end

