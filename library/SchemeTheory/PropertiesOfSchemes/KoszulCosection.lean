/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/KoszulCosection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Closed.Transport
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Preliminaries.CommutativeAlgebra.ExteriorPower.KoszulExact
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.FlatSurjective
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.KoszulContractionStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget
public import SchemeTheory.Divisors.RegularSequence.KoszulAcyclicity
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# The Koszul complex of a cosection

Let `ℰ` be a module on a scheme `Y` and `φ : ℰ ⟶ 𝒪_Y`. The Koszul complex of `φ` has `⋀ⁿ ℰ` in
degree `n` and the contraction with `φ` as differential.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.koszulDifferential`: the contraction `⋀ⁿ⁺¹ ℰ ⟶ ⋀ⁿ ℰ`
* `AlgebraicGeometry.Scheme.Modules.koszulChainComplex`: the Koszul complex
* `AlgebraicGeometry.Scheme.Modules.koszulStalkDual`: the functional on the stalk of `ℰ` given by
  `φ`

## Main results

* `AlgebraicGeometry.Scheme.Modules.koszulChainComplex_exactAt_succ_of_forall`: the complex is exact
  in positive degrees if at every point the functional takes the value `1` or is a Koszul-regular
  sequence on a basis of the stalk.
* `AlgebraicGeometry.Scheme.Modules.exteriorGenerator_comp_koszulDifferential_zero`: the first
  differential is `φ`.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
* [Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace exteriorPower

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The contractions `exteriorPower.contraction` and `exteriorPower.contract` agree. -/
theorem contraction_eq_contract (ψ : Module.Dual R M) (n : ℕ) :
    contraction ψ n = contract ψ n :=
  contraction_eq_koszulD ψ n

/-- The Koszul complex of a functional that takes the value `1` is exact ([Stacks, Tag 0626]). -/
theorem contraction_exact_of_apply_eq_one (ψ : Module.Dual R M) {e : M} (he : ψ e = 1)
    (n : ℕ) : Function.Exact (contraction ψ (n + 1)) (contraction ψ n) := by
  rw [contraction_eq_contract, contraction_eq_contract]
  exact contract_exact_of_apply_eq_one ψ he n

/-- The Koszul complex of a functional that is a Koszul-regular sequence on a basis is exact in
positive degrees. -/
theorem contraction_exact_of_basis {r : ℕ} (ψ : Module.Dual R M) (b : Module.Basis (Fin r) R M)
    (hreg : Koszul.IsKoszulRegular fun j ↦ ψ (b j)) (n : ℕ) :
    Function.Exact (contraction ψ (n + 1)) (contraction ψ n) := by
  set f : Fin r → R := fun j ↦ ψ (b j)
  have hexact : Function.Exact (Koszul.d (Koszul.seqDual f) (n + 1))
      (Koszul.d (Koszul.seqDual f) n) := by
    have h := hreg (n + 1) (Nat.succ_ne_zero n)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
      CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
    change Function.Exact (ModuleCat.Hom.hom ((Koszul.seqComplex f).d (n + 1 + 1) (n + 1)))
      (ModuleCat.Hom.hom ((Koszul.seqComplex f).d (n + 1) n)) at h
    rw [Koszul.seqComplex_d, Koszul.seqComplex_d] at h
    exact h
  set g : M ≃ₗ[R] (Fin r → R) := b.equivFun
  have hξ : Koszul.seqDual f ∘ₗ g.toLinearMap = ψ := by
    refine b.ext fun j ↦ ?_
    simp [g, f, Koszul.seqDual_apply, Module.Basis.equivFun_apply, Finsupp.single_apply]
  let e : ∀ p : ℕ, ⋀[R]^p M ≃ₗ[R] ⋀[R]^p (Fin r → R) := fun p ↦
    LinearEquiv.ofLinearMap (map p g.toLinearMap) (map p g.symm.toLinearMap)
      (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)
  have hnat : ∀ p : ℕ, Koszul.d (Koszul.seqDual f) p ∘ₗ (e (p + 1)).toLinearMap =
      (e p).toLinearMap ∘ₗ contraction ψ p := fun p ↦ by
    rw [← contraction_eq_koszulD, ← hξ]
    exact (map_comp_contraction (Koszul.seqDual f) g.toLinearMap p).symm
  exact (Function.Exact.iff_of_ladder_linearEquiv (hnat (n + 1)) (hnat n)).1 hexact

end exteriorPower

namespace AlgebraicGeometry.Scheme.Modules

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {Y : Scheme.{u}} (ℰ : Y.Modules) (φ : ℰ ⟶ SheafOfModules.unit Y.ringCatSheaf)

/-- The Koszul differential `⋀ⁿ⁺¹ ℰ ⟶ ⋀ⁿ ℰ` of `φ`, the contraction with `φ` ([Stacks, Tag
062K]). -/
def koszulDifferential (n : ℕ) :
    exteriorPower ℰ ((n + 1 : ℕ) : ℤ) ⟶ exteriorPower ℰ (n : ℤ) :=
  SheafOfModules.exteriorContraction (Osharp := Y.sheaf) ℰ (exteriorAlgebra ℰ)
    (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) φ n

/-- The composite of two Koszul differentials is zero. -/
@[reassoc (attr := simp)]
theorem koszulDifferential_comp (n : ℕ) :
    koszulDifferential ℰ φ (n + 1) ≫ koszulDifferential ℰ φ n = 0 :=
  SheafOfModules.exteriorContraction_comp_exteriorContraction (Osharp := Y.sheaf) ℰ
    (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) φ n

/-- The Koszul complex of `φ : ℰ ⟶ 𝒪_Y`, with `⋀ⁿ ℰ` in degree `n`. -/
def koszulChainComplex : ChainComplex Y.Modules ℕ :=
  ChainComplex.of (fun n ↦ exteriorPower ℰ (n : ℤ))
    (fun n ↦ koszulDifferential ℰ φ n) (fun n ↦ koszulDifferential_comp ℰ φ n)

/-- The differentials of the Koszul complex. -/
theorem koszulChainComplex_d (n : ℕ) :
    (koszulChainComplex ℰ φ).d (n + 1) n = koszulDifferential ℰ φ n :=
  ChainComplex.of_d (fun k : ℕ ↦ exteriorPower ℰ (k : ℤ))
    (fun k : ℕ ↦ koszulDifferential ℰ φ k) n

/-- Under `ℰ ≅ ⋀¹ ℰ` and `⋀⁰ ℰ ≅ 𝒪_Y` the first Koszul differential is `φ`. -/
theorem exteriorGenerator_comp_koszulDifferential_zero :
    exteriorGenerator ℰ ≫ koszulDifferential ℰ φ 0 ≫
      (SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit.hom = φ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  have hι : ∀ p : ℕ, ((exteriorAlgebra ℰ).extPowCmp (hO := (Sheaf.toRingCat
      (Opens.grothendieckTopology Y) Y.sheaf).property) (exteriorGenerator ℰ)
      (isExteriorAlgebra_exteriorAlgebra ℰ).1 p).app U (exteriorPower.ιMulti _ p fun _ ↦ s) =
      (exteriorAlgebra ℰ).toPresheafGradedAlgebra.homogeneousProd U p
        fun _ ↦ (exteriorGenerator ℰ).val.app U s := fun p ↦
    DCAG.GradedAlgebra.extCmpSections_ιMulti
      (exteriorAlgebra ℰ).toPresheafGradedAlgebra (exteriorGenerator ℰ).val
      (fun Y y ↦ (isExteriorAlgebra_exteriorAlgebra ℰ).1 Y y) p U fun _ ↦ s
  have h1 : (exteriorGenerator ℰ).val.app U s = _ := ((hι 1).trans
    (eq_of_heq ((exteriorAlgebra ℰ).toPresheafGradedAlgebra.one_mul 1 U _))).symm
  have h2 := SheafOfModules.extPowCmp_app_exteriorContraction_one (Osharp := Y.sheaf) ℰ
    (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) φ U s
  change (SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit.hom.val.app U
    ((koszulDifferential ℰ φ 0).val.app U ((exteriorGenerator ℰ).val.app U s)) = _
  rw [h1]
  refine (congrArg _ h2).trans ?_
  refine (congrArg (fun w ↦ ((SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit.hom.val.app
    U).hom w) (LinearMap.map_smul (((exteriorAlgebra ℰ).extPowCmp (hO := (Sheaf.toRingCat
      (Opens.grothendieckTopology Y) Y.sheaf).property) (exteriorGenerator ℰ)
      (isExteriorAlgebra_exteriorAlgebra ℰ).1 0).app U).hom
      (SheafOfModules.unitDualApp φ U s) _)).trans ?_
  refine (congrArg (fun w ↦ ((SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit.hom.val.app
    U).hom (SheafOfModules.unitDualApp φ U s • w)) (hι 0)).trans ?_
  refine (LinearMap.map_smul ((SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit.hom.val.app
    U).hom (SheafOfModules.unitDualApp φ U s) _).trans ?_
  refine (congrArg (fun z ↦ SheafOfModules.unitDualApp φ U s • z)
    ((SheafOfModules.algebras _ ℰ).exteriorPieceZeroIsoUnit_one U)).trans ?_
  exact mul_one (SheafOfModules.unitDualApp φ U s)

variable {ℰ}

/-- The functional on the stalk of `ℰ` at `x` given by `φ`. -/
def koszulStalkDual (x : Y) :
    ↑(TopCat.Presheaf.stalk ℰ.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
      ↑(TopCat.Presheaf.stalk Y.sheaf.obj x) :=
  (DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv Y.sheaf x).toLinearMap ∘ₗ
    PresheafOfModules.stalkMapL x φ.val

/-- The functional `koszulStalkDual φ x` maps the germ of a section to the germ of its image under
`φ`. -/
theorem koszulStalkDual_germ (x : Y) (V : Y.Opens) (hv : x ∈ V)
    (t : ℰ.val.obj (Opposite.op V)) :
    koszulStalkDual φ x (TopCat.Presheaf.germ ℰ.val.presheaf V x hv t) =
      TopCat.Presheaf.germ Y.sheaf.obj V x hv (SheafOfModules.unitDualApp φ (Opposite.op V) t) :=
  Eq.trans (congrArg (DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv Y.sheaf x)
    (PresheafOfModules.stalkMapL_germ x φ.val V hv t))
    (DCAG.AlgebraicGeometry.ProjEulerSequence.unitStalkCommEquiv_germ Y.sheaf x V hv _)

/-- The stalk of the Koszul differential is the Koszul differential of the stalk. -/
theorem exteriorPowerStalkEquiv_stalkMapL_koszulDifferential (x : Y) (m : ℕ)
    (t : ↑(TopCat.Presheaf.stalk (exteriorPower ℰ ((m + 1 : ℕ) : ℤ)).val.presheaf x)) :
    SheafOfModules.exteriorPowerStalkEquiv (Osharp := Y.sheaf)
      (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) m x
        (PresheafOfModules.stalkMapL x (koszulDifferential ℰ φ m).val t) =
      exteriorPower.contraction (koszulStalkDual φ x) m
        (SheafOfModules.exteriorPowerStalkEquiv (Osharp := Y.sheaf)
          (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ)
          (m + 1) x t) :=
  SheafOfModules.exteriorPowerStalkEquiv_stalkMapL_exteriorContraction (Osharp := Y.sheaf)
    (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) φ m x
    (koszulStalkDual φ x) (koszulStalkDual_germ φ x) t

/-- The Koszul complex of `φ` is exact in degree `n + 1` if the Koszul complexes of all stalks
are. -/
theorem koszulChainComplex_exactAt_succ (n : ℕ)
    (h : ∀ x : Y, Function.Exact (exteriorPower.contraction (koszulStalkDual φ x) (n + 1))
      (exteriorPower.contraction (koszulStalkDual φ x) n)) :
    (koszulChainComplex ℰ φ).ExactAt (n + 1) := by
  refine (DCAG.RegularSequence.exactAt_iff_forall_stalkAbFunctor_exactAt (Osharp := Y.sheaf)
    (koszulChainComplex ℰ φ) (n + 1)).2 fun x ↦ ?_
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.ab_exact_iff_function_exact]
  change Function.Exact
    (PresheafOfModules.stalkMapL x ((koszulChainComplex ℰ φ).d (n + 1 + 1) (n + 1)).val)
    (PresheafOfModules.stalkMapL x ((koszulChainComplex ℰ φ).d (n + 1) n).val)
  rw [koszulChainComplex_d, koszulChainComplex_d]
  let e : ∀ m : ℕ, _ := fun m ↦ (SheafOfModules.exteriorPowerStalkEquiv (Osharp := Y.sheaf)
      (exteriorAlgebra ℰ) (exteriorGenerator ℰ) (isExteriorAlgebra_exteriorAlgebra ℰ) m x)
  refine (Function.Exact.iff_of_ladder_addEquiv (e (n + 1 + 1)).toAddEquiv
    (e (n + 1)).toAddEquiv (e n).toAddEquiv
    (f₁₂ := (PresheafOfModules.stalkMapL x (koszulDifferential ℰ φ (n + 1)).val).toAddMonoidHom)
    (f₂₃ := (PresheafOfModules.stalkMapL x (koszulDifferential ℰ φ n).val).toAddMonoidHom)
    (g₁₂ := (exteriorPower.contraction (koszulStalkDual φ x) (n + 1)).toAddMonoidHom)
    (g₂₃ := (exteriorPower.contraction (koszulStalkDual φ x) n).toAddMonoidHom)
    ?_ ?_).1 (h x)
  · exact AddMonoidHom.ext fun t ↦
      (exteriorPowerStalkEquiv_stalkMapL_koszulDifferential φ x (n + 1) t).symm
  · exact AddMonoidHom.ext fun t ↦
      (exteriorPowerStalkEquiv_stalkMapL_koszulDifferential φ x n t).symm

/-- The Koszul complex of `φ` is exact in positive degrees if at every point the functional on the
stalk takes the value `1` or is a Koszul-regular sequence on a basis. -/
theorem koszulChainComplex_exactAt_succ_of_forall {r : ℕ}
    (h : ∀ x : Y, (∃ e, koszulStalkDual φ x e = 1) ∨
      ∃ b : Module.Basis (Fin r) ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)
          ↑(TopCat.Presheaf.stalk ℰ.val.presheaf x),
        Koszul.IsKoszulRegular fun j ↦ koszulStalkDual φ x (b j))
    (n : ℕ) : (koszulChainComplex ℰ φ).ExactAt (n + 1) := by
  refine koszulChainComplex_exactAt_succ φ n fun x ↦ ?_
  rcases h x with ⟨e, he⟩ | ⟨b, hb⟩
  · exact exteriorPower.contraction_exact_of_apply_eq_one _ he n
  · exact exteriorPower.contraction_exact_of_basis _ b hb n

end AlgebraicGeometry.Scheme.Modules
