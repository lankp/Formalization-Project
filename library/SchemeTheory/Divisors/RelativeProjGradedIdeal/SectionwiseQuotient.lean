/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/SectionwiseQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.Basic
public import SchemeTheory.Schemes.QcohShortExact.QcohExtension

/-!
# The quotient of a sheaf-level graded algebra by a graded ideal

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` and `ℐ` a graded ideal. The quotient
`𝒜/ℐ` is in each degree the sheafification of the quotient of the sections, with its quotient map `𝒜
⟶ 𝒜/ℐ`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjGradedIdeal.presheafMul`: the multiplication of `𝒜` as a
  bilinear map of the underlying presheaves of modules
* `…preQuotPiece`: the degree-`n` piece of the sectionwise quotient of `𝒜` by `ℐ`: the presheaf of
  modules `U ↦ Γ(U, 𝒜_n)/ℐ_n(U)`
* `…preQuotProj`: the projection of `𝒜_n` onto the degree-`n` piece of the sectionwise quotient
* `…quotMul`: the multiplication of the sectionwise quotient `𝒜/ℐ`
* `…preQuotOne`: the unit of the sectionwise quotient: the class of the unit of `𝒜`
* `…quotPresheafAlgebra`: the sectionwise quotient `𝒜/ℐ`, as a graded algebra of presheaves of
  modules: in degree `n` the presheaf `U ↦ Γ(U, 𝒜_n)/ℐ_n(U)`, with the multiplication and unit of
  `𝒜`
* `…quotSheafAlgebra`: the quotient `𝒜/ℐ` as a sheaf of graded `𝒪_S`-algebras: the degreewise
  sheafification of the sectionwise quotient
* `…IsQuasicoherentQuotPieces`: every homogeneous piece of `𝒜/ℐ` is quasi-coherent
* `…coforkDesc`: the morphism out of `(𝒜/ℐ)_n` determined by a cokernel cofork: the sectionwise
  descent, carried through `quotHomEquiv`
* `…quotSheafGradedAlgebra`: the quotient `𝒜/ℐ` as a commutative, nonnegatively graded,
  quasi-coherent `𝒪_S`-algebra
* `…quotShortComplex`: the short complex `ℐ_n ⟶ 𝒜_n ⟶ (𝒜/ℐ)_n`
* `…quotAmbientHom`: the canonical morphism `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)`

## Main results

* `…piece_mul_mem_right`: a graded ideal absorbs multiplication in the second variable too
* `…preQuotProj_app_eq_zero_iff`: a local section of `𝒜_n` dies in the sectionwise quotient exactly
  when it lies in `ℐ_n`
* `…quotMul_comm`
* `…isCommutative_quotSheafAlgebra`: the multiplication of `𝒜/ℐ` is commutative, in every pair of
  degrees
* `…vanishesInNegativeDegrees_quotSheafAlgebra`: `𝒜/ℐ` is concentrated in nonnegative degrees
* `…quotSheafAlgebra_mul_unit`: the multiplication of `𝒜/ℐ` on the unit-images of two classes is the
  unit-image of the class of their product
* `…quotMkAppIsColimit`: `(𝒜/ℐ)_n` is a cokernel of the inclusion `ℐ_n ⟶ 𝒜_n`, with `quotMkApp` the
  projection
* `…isQuasicoherentQuotPieces`: quasi-coherence of the pieces of `𝒜/ℐ`, when the pieces of `ℐ` are
  quasi-coherent: the degree-`n` piece is a cokernel of a morphism of quasi-coherent modules
* `…shortExact_quotShortComplex`: `ℐ_n ⟶ 𝒜_n ⟶ (𝒜/ℐ)_n` is short exact
* `…surjective_quotMkApp_app`: the quotient homomorphism is surjective on the sections over an
  affine open, when the pieces of `ℐ` are quasi-coherent
* `…surjectiveOnAffineSections_quotMk`: the quotient homomorphism is degreewise surjective on the
  sections over the affine opens of the base
* `…isClosedImmersion_quotAmbientHom`: `Proj_S(𝒜/ℐ)` is a closed subscheme of `Proj_S(𝒜)`
* `…quotMkApp_app_eq_zero_iff`: a local section of `𝒜_n` dies in `(𝒜/ℐ)_n` exactly when it lies in
  `ℐ_n`, over every open of the base

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 0802](https://stacks.math.columbia.edu/tag/0802)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

namespace DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}} (𝒜 : SheafGradedAlgebra S) (ℐ : GradedIdeal 𝒜)

/-! ### The multiplication of `𝒜` as a bilinear map of presheaves of modules -/

/-- The multiplication of `𝒜` as a bilinear map of the underlying presheaves of modules. -/
def presheafMul (i j : ℤ) :
    DCAG.BilinearMap (𝒜.piece i).val (𝒜.piece j).val (𝒜.piece (i + j)).val where
  app X := (𝒜.mul i j).app X.unop
  map_smul_left X r x y := (𝒜.mul i j).map_smul_left X.unop r x y
  map_smul_right X r x y := (𝒜.mul i j).map_smul_right X.unop r x y
  naturality f x y := (𝒜.mul i j).naturality (leOfHom f.unop) x y

/-- `presheafMul` evaluated at `op U` is the multiplication of `𝒜` over `U`. -/
@[simp]
theorem presheafMul_app (i j : ℤ) (U : S.Opens) :
    (presheafMul 𝒜 i j).app (op U) = (𝒜.mul i j).app U := rfl

/-! ### Membership in a graded ideal, transported along an equality of degrees -/

/-- Membership in a graded ideal transported along an equality of degrees: the two sections are
heterogeneously equal and live in the pieces of the two equal degrees. -/
theorem mem_piece_congr {m n : ℤ} (h : m = n) (U : S.Opens) {x : Γ(𝒜.piece m, U)}
    {y : Γ(𝒜.piece n, U)} (hxy : HEq x y)
    (hx : x ∈ (ℐ.piece m).toSubmodule.obj (op U)) :
    y ∈ (ℐ.piece n).toSubmodule.obj (op U) := by
  subst h
  rw [← eq_of_heq hxy]
  exact hx

/-- A graded ideal absorbs multiplication in the second variable too. -/
theorem piece_mul_mem_right (i j : ℤ) (U : S.Opens) (a : Γ(𝒜.piece i, U)) {x : Γ(𝒜.piece j, U)}
    (hx : x ∈ (ℐ.piece j).toSubmodule.obj (op U)) :
    (𝒜.mul i j).app U a x ∈ (ℐ.piece (i + j)).toSubmodule.obj (op U) :=
  mem_piece_congr 𝒜 ℐ (add_comm j i) U (𝒜.mul_comm j i U x a) (ℐ.mul_mem j i U hx a)

/-! ### The sectionwise quotient -/

/-- The degree-`n` piece of the sectionwise quotient of `𝒜` by `ℐ`: the presheaf of modules
`U ↦ Γ(U, 𝒜_n)/ℐ_n(U)`. -/
def preQuotPiece (n : ℤ) : PresheafOfModules.{u} S.ringCatSheaf.obj :=
  DCAG.quotPresheaf (ℐ.piece n).ι.val

/-- The projection of `𝒜_n` onto the degree-`n` piece of the sectionwise quotient. -/
def preQuotProj (n : ℤ) : (𝒜.piece n).val ⟶ preQuotPiece 𝒜 ℐ n :=
  DCAG.quotπ (ℐ.piece n).ι.val

/-- Membership in a submodule over `U` means being the image of a section of the submodule. -/
private theorem mem_iff_exists_ι_app {M : S.Modules} (N : M.Submodule) (U : S.Opens)
    (a : M.val.obj (op U)) : a ∈ N.toSubmodule.obj (op U) ↔ ∃ x, N.ι.val.app (op U) x = a := by
  rw [← AlgebraicGeometry.range_submodule_ι_app N U]
  exact LinearMap.mem_range

/-- A local section of `𝒜_n` dies in the sectionwise quotient exactly when it lies in `ℐ_n`. -/
theorem preQuotProj_app_eq_zero_iff (n : ℤ) (U : S.Opens) (a : Γ(𝒜.piece n, U)) :
    (preQuotProj 𝒜 ℐ n).app (op U) a = 0 ↔ a ∈ (ℐ.piece n).toSubmodule.obj (op U) :=
  (DCAG.quotπ_eq_zero_iff (ℐ.piece n).ι.val a).trans
    (Iff.of_eq (congrArg (fun N : _root_.Submodule Γ(S, U) Γ(𝒜.piece n, U) => a ∈ N)
      (AlgebraicGeometry.range_submodule_ι_app (ℐ.piece n) U)))

/-- A local section of a submodule, read in the ambient module, lies in the submodule. -/
theorem ι_app_mem {M : S.Modules} (N : M.Submodule) (U : S.Opens)
    (x : Γ(N.toSheafOfModules, U)) : N.ι.val.app (op U) x ∈ N.toSubmodule.obj (op U) := by
  exact (mem_iff_exists_ι_app N U _).2 ⟨x, rfl⟩

/-! ### The multiplication of the sectionwise quotient -/

/-- The multiplication of `𝒜` followed by the projection, descended in the first variable. -/
def quotMulLeft (i j : ℤ) :
    DCAG.BilinearMap (preQuotPiece 𝒜 ℐ i) (𝒜.piece j).val (preQuotPiece 𝒜 ℐ (i + j)) :=
  DCAG.BilinearMap.quotDescBil (ℐ.piece i).ι.val
    ((presheafMul 𝒜 i j).postcomp (preQuotProj 𝒜 ℐ (i + j)))
    fun U x y =>
      (preQuotProj_app_eq_zero_iff 𝒜 ℐ (i + j) U.unop _).2
        (ℐ.mul_mem i j U.unop (ι_app_mem (ℐ.piece i) U.unop x) y)

/-- `quotMulLeft` on the class of `a` and on `b` is the class of the product `a * b`. -/
@[simp]
theorem quotMulLeft_app (i j : ℤ) (U : S.Opens) (a : Γ(𝒜.piece i, U)) (b : Γ(𝒜.piece j, U)) :
    (quotMulLeft 𝒜 ℐ i j).app (op U) ((preQuotProj 𝒜 ℐ i).app (op U) a) b =
      (preQuotProj 𝒜 ℐ (i + j)).app (op U) ((𝒜.mul i j).app U a b) := rfl

/-- The multiplication of the sectionwise quotient `𝒜/ℐ`. -/
def quotMul (i j : ℤ) :
    DCAG.BilinearMap (preQuotPiece 𝒜 ℐ i) (preQuotPiece 𝒜 ℐ j) (preQuotPiece 𝒜 ℐ (i + j)) :=
  (DCAG.BilinearMap.quotDescBil (ℐ.piece j).ι.val (quotMulLeft 𝒜 ℐ i j).flip
    (by
      intro U x y
      obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece i).ι.val U y
      exact (preQuotProj_app_eq_zero_iff 𝒜 ℐ (i + j) U.unop _).2
        (piece_mul_mem_right 𝒜 ℐ i j U.unop a (ι_app_mem (ℐ.piece j) U.unop x)))).flip

/-- The multiplication of the sectionwise quotient on the classes of `a` and `b` is the class of
the product `a * b`. -/
@[simp]
theorem quotMul_app (i j : ℤ) (U : S.Opens) (a : Γ(𝒜.piece i, U)) (b : Γ(𝒜.piece j, U)) :
    (quotMul 𝒜 ℐ i j).app (op U) ((preQuotProj 𝒜 ℐ i).app (op U) a)
        ((preQuotProj 𝒜 ℐ j).app (op U) b) =
      (preQuotProj 𝒜 ℐ (i + j)).app (op U) ((𝒜.mul i j).app U a b) := rfl

/-- The unit of the sectionwise quotient: the class of the unit of `𝒜`. -/
def preQuotOne : (preQuotPiece 𝒜 ℐ 0).sections :=
  PresheafOfModules.sectionsMk (fun X => (preQuotProj 𝒜 ℐ 0).app X (𝒜.one X.unop))
    fun {X Y} f => by
      rw [show (preQuotPiece 𝒜 ℐ 0).map f ((preQuotProj 𝒜 ℐ 0).app X (𝒜.one X.unop)) =
          (preQuotProj 𝒜 ℐ 0).app Y ((𝒜.piece 0).val.map f (𝒜.one X.unop)) from
        DCAG.restr_quotπ (ℐ.piece 0).ι.val f (𝒜.one X.unop)]
      exact congrArg ((preQuotProj 𝒜 ℐ 0).app Y) (𝒜.one_res (leOfHom f.unop))

/-- The unit of the sectionwise quotient, over `U`, is the class of the unit of `𝒜` over `U`. -/
@[simp]
theorem preQuotOne_eval (U : S.Opens) :
    (preQuotOne 𝒜 ℐ).eval (op U) = (preQuotProj 𝒜 ℐ 0).app (op U) (𝒜.one U) := rfl

/-! ### The sectionwise quotient as a graded algebra of presheaves of modules -/

/-- The sectionwise quotient `𝒜/ℐ`, as a graded algebra of presheaves of modules: in degree `n` the
presheaf `U ↦ Γ(U, 𝒜_n)/ℐ_n(U)`, with the multiplication and unit of `𝒜`. -/
def quotPresheafAlgebra : DCAG.GradedAlgebra (preQuotPiece 𝒜 ℐ) where
  mul := quotMul 𝒜 ℐ
  one := preQuotOne 𝒜 ℐ
  mul_assoc i j k X x y z := by
    obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece i).ι.val X x
    obtain ⟨b, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece j).ι.val X y
    obtain ⟨c, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece k).ι.val X z
    exact DCAG.heq_apply _ _ (fun n s => (preQuotProj 𝒜 ℐ n).app X s) (add_assoc i j k)
      (𝒜.mul_assoc i j k X.unop a b c)
  one_mul i X x := by
    obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece i).ι.val X x
    exact DCAG.heq_apply _ _ (fun n s => (preQuotProj 𝒜 ℐ n).app X s) (zero_add i)
      (𝒜.one_mul i X.unop a)
  mul_one i X x := by
    obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece i).ι.val X x
    exact DCAG.heq_apply _ _ (fun n s => (preQuotProj 𝒜 ℐ n).app X s) (add_zero i)
      (𝒜.mul_one i X.unop a)

/-- The multiplication of `quotPresheafAlgebra` is `quotMul`. -/
@[simp]
theorem quotPresheafAlgebra_mul (i j : ℤ) : (quotPresheafAlgebra 𝒜 ℐ).mul i j = quotMul 𝒜 ℐ i j :=
  rfl

/-- The unit of `quotPresheafAlgebra` is `preQuotOne`. -/
@[simp]
theorem quotPresheafAlgebra_one : (quotPresheafAlgebra 𝒜 ℐ).one = preQuotOne 𝒜 ℐ := rfl

/-- The multiplication of the sectionwise quotient is commutative, in every pair of degrees: the two
sides are the classes of the two sides of the commutativity of `𝒜`, which live in the pieces of the
degrees `i + j` and `j + i`. -/
theorem quotMul_comm (i j : ℤ) (X : (S.Opens)ᵒᵖ) (x : (preQuotPiece 𝒜 ℐ i).obj X)
    (y : (preQuotPiece 𝒜 ℐ j).obj X) :
    HEq ((quotMul 𝒜 ℐ i j).app X x y) ((quotMul 𝒜 ℐ j i).app X y x) := by
  obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece i).ι.val X x
  obtain ⟨b, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece j).ι.val X y
  exact DCAG.heq_apply _ _ (fun n s => (preQuotProj 𝒜 ℐ n).app X s) (add_comm i j)
    (𝒜.mul_comm i j X.unop a b)

/-- A local section of a zero object of `S.Modules` vanishes. -/
private theorem eq_zero_of_isZero {M : S.Modules} (h : IsZero M) {X : (S.Opens)ᵒᵖ}
    (a : M.val.obj X) : a = 0 :=
  congrArg (fun φ : M ⟶ M => φ.val.app X a) ((IsZero.iff_id_eq_zero M).mp h)

/-- Every local section of a negative-degree piece of the sectionwise quotient vanishes. -/
theorem preQuotPiece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : (S.Opens)ᵒᵖ)
    (t : (preQuotPiece 𝒜 ℐ n).obj X) : t = 0 := by
  obtain ⟨a, rfl⟩ := DCAG.quotπ_surjective (ℐ.piece n).ι.val X t
  rw [eq_zero_of_isZero (𝒜.negative_isZero n hn) a]
  exact map_zero _

/-! ### The quotient as a sheaf of graded algebras -/

/-- The quotient `𝒜/ℐ` as a sheaf of graded `𝒪_S`-algebras: the degreewise sheafification of the
sectionwise quotient. -/
def quotSheafAlgebra : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf :=
  (quotPresheafAlgebra 𝒜 ℐ).sheafify (𝟙 S.ringCatSheaf.obj)

/-- The multiplication of `𝒜/ℐ` on the unit-images of two classes is the unit-image of the class
of their product. -/
theorem quotSheafAlgebra_mul_unit (i j : ℤ) (X : (S.Opens)ᵒᵖ) (x : (preQuotPiece 𝒜 ℐ i).obj X)
    (y : (preQuotPiece 𝒜 ℐ j).obj X) :
    ((quotSheafAlgebra 𝒜 ℐ).mul i j).app X
        (PresheafOfModules.Hom.app
          (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ i)) X x)
        (PresheafOfModules.Hom.app
          (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ j)) X y) =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ (i + j))) X
        ((quotMul 𝒜 ℐ i j).app X x y) :=
  (quotPresheafAlgebra 𝒜 ℐ).sheafify_mul_unit (𝟙 S.ringCatSheaf.obj) i j X x y

/-- The multiplication of `𝒜/ℐ` is commutative, in every pair of degrees. -/
theorem isCommutative_quotSheafAlgebra : IsCommutative (quotSheafAlgebra 𝒜 ℐ) :=
  fun i j U a b =>
    DCAG.GradedAlgebra.heq_sheafify_mul_comm (𝟙 S.ringCatSheaf.obj)
      (quotPresheafAlgebra 𝒜 ℐ) (quotMul_comm 𝒜 ℐ) i j U.unop a b

/-- `𝒜/ℐ` is concentrated in nonnegative degrees. -/
theorem vanishesInNegativeDegrees_quotSheafAlgebra :
    VanishesInNegativeDegrees (quotSheafAlgebra 𝒜 ℐ) := by
  intro n hn U x
  refine DCAG.eq_of_isSeparated ((quotSheafAlgebra 𝒜 ℐ).piece n)
    (DCAG.liftSieve_mem (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n) x) ?_
  rintro Y f ⟨t, ht⟩
  have ht' : PresheafOfModules.Hom.app (PresheafOfModules.sheafifyUnit
      (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)) (op Y) t =
    ((quotSheafAlgebra 𝒜 ℐ).piece n).val.map f.op x := ht
  rw [← ht', preQuotPiece_eq_zero_of_neg 𝒜 ℐ hn (op Y) t]
  exact (map_zero _).trans (map_zero _).symm

/-! ### The quotient as sheaf-level graded algebra data -/

/-- Every homogeneous piece of `𝒜/ℐ` is quasi-coherent. -/
def IsQuasicoherentQuotPieces : Prop :=
  ∀ n : ℤ, (((quotSheafAlgebra 𝒜 ℐ).piece n : S.Modules)).IsQuasicoherent

variable (hqc : IsQuasicoherentQuotPieces 𝒜 ℐ)

/-- The quotient `𝒜/ℐ` as a commutative, nonnegatively graded, quasi-coherent `𝒪_S`-algebra. -/
def quotSheafGradedAlgebra : SheafGradedAlgebra S :=
  toSheafGradedAlgebra (quotSheafAlgebra 𝒜 ℐ) (isCommutative_quotSheafAlgebra 𝒜 ℐ)
    (vanishesInNegativeDegrees_quotSheafAlgebra 𝒜 ℐ) hqc

/-! ### The quotient homomorphism -/

/-- The degree-`n` component of the quotient homomorphism `𝒜 ⟶ 𝒜/ℐ`: the class of a local
section, read in the sheafification. -/
def quotMkApp (n : ℤ) : 𝒜.piece n ⟶ (quotSheafAlgebra 𝒜 ℐ).piece n :=
  ⟨preQuotProj 𝒜 ℐ n ≫ PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)⟩

/-- Over `U`, `quotMkApp` sends a local section of `𝒜_n` to the image under the sheafification
unit of its class in the sectionwise quotient. -/
@[simp]
theorem quotMkApp_app (n : ℤ) (U : S.Opens) (a : Γ(𝒜.piece n, U)) :
    (quotMkApp 𝒜 ℐ n).app U a =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)) (op U)
        ((preQuotProj 𝒜 ℐ n).app (op U) a) := rfl

/-- The quotient homomorphism `𝒜 ⟶ 𝒜/ℐ` of sheaf-level graded algebras. -/
def quotMk : SheafGradedAlgebraHom 𝒜 (quotSheafGradedAlgebra 𝒜 ℐ hqc) where
  app n := quotMkApp 𝒜 ℐ n
  app_mul i j U a b :=
    (quotSheafAlgebra_mul_unit 𝒜 ℐ i j (op U) ((preQuotProj 𝒜 ℐ i).app (op U) a)
      ((preQuotProj 𝒜 ℐ j).app (op U) b)).symm
  app_one _ := rfl

/-! ### The quotient homomorphism is a cokernel of the inclusion of the ideal -/

/-- Morphisms of sheaves of modules out of `(𝒜/ℐ)_n` are morphisms of presheaves of modules out of
the sectionwise quotient. -/
def quotHomEquiv (n : ℤ) (T : S.Modules) :
    ((quotSheafAlgebra 𝒜 ℐ).piece n ⟶ T) ≃ (preQuotPiece 𝒜 ℐ n ⟶ T.val) :=
  (SheafOfModules.fullyFaithfulForget S.ringCatSheaf).homEquiv.trans
    (PresheafOfModules.homEquivOfIsLocallyBijective
      (f := PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)) T.isSheaf)

/-- `quotHomEquiv` precomposes a morphism out of `(𝒜/ℐ)_n` with the sheafification unit. -/
theorem quotHomEquiv_apply (n : ℤ) (T : S.Modules)
    (φ : (quotSheafAlgebra 𝒜 ℐ).piece n ⟶ T) :
    quotHomEquiv 𝒜 ℐ n T φ =
      PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n) ≫ φ.val := rfl

/-- The quotient homomorphism kills the inclusion of the ideal. -/
theorem ι_comp_quotMkApp (n : ℤ) : (ℐ.piece n).ι ≫ quotMkApp 𝒜 ℐ n = 0 := by
  ext U x
  change PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)) U
      ((preQuotProj 𝒜 ℐ n).app U ((ℐ.piece n).ι.val.app U x)) = 0
  exact Eq.trans
    (congrArg (PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n)) U)
      (DCAG.quotπ_app_comp_apply (ℐ.piece n).ι.val x))
    (map_zero _)

section Cokernel

variable (n : ℤ) (s : CokernelCofork ((ℐ.piece n).ι))

/-- The sectionwise condition of a cokernel cofork of the inclusion of the ideal. -/
theorem coforkCondition :
    (ℐ.piece n).ι.val ≫ (Cofork.π s).val = 0 :=
  congrArg (fun φ : (ℐ.piece n).toSheafOfModules ⟶ s.pt => φ.val)
    (CokernelCofork.condition s)

/-- The morphism out of `(𝒜/ℐ)_n` determined by a cokernel cofork: the sectionwise descent,
carried through `quotHomEquiv`. -/
def coforkDesc : (quotSheafAlgebra 𝒜 ℐ).piece n ⟶ s.pt :=
  (quotHomEquiv 𝒜 ℐ n s.pt).symm
    (DCAG.quotDesc (ℐ.piece n).ι.val (Cofork.π s).val (coforkCondition 𝒜 ℐ n s))

/-- The descent reads, after the sheafification unit, as the sectionwise descent. -/
theorem unit_comp_coforkDesc :
    PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n) ≫
        (coforkDesc 𝒜 ℐ n s).val =
      DCAG.quotDesc (ℐ.piece n).ι.val (Cofork.π s).val (coforkCondition 𝒜 ℐ n s) :=
  (quotHomEquiv_apply 𝒜 ℐ n s.pt (coforkDesc 𝒜 ℐ n s)).symm.trans
    ((quotHomEquiv 𝒜 ℐ n s.pt).apply_symm_apply _)

/-- The defining equation of the descent, read on the sectionwise quotient. -/
theorem preQuotProj_comp_unit_comp_coforkDesc :
    preQuotProj 𝒜 ℐ n ≫ PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj)
        (preQuotPiece 𝒜 ℐ n) ≫ (coforkDesc 𝒜 ℐ n s).val = (Cofork.π s).val := by
  rw [unit_comp_coforkDesc]
  exact DCAG.quotπ_comp_quotDesc _ _ _

/-- `(𝒜/ℐ)_n` is a cokernel of the inclusion `ℐ_n ⟶ 𝒜_n`, with `quotMkApp` the projection. -/
def quotMkAppIsColimit :
    IsColimit (CokernelCofork.ofπ (quotMkApp 𝒜 ℐ n) (ι_comp_quotMkApp 𝒜 ℐ n)) :=
  Cofork.IsColimit.mk _ (fun s => coforkDesc 𝒜 ℐ n s)
    (fun s => (SheafOfModules.fullyFaithfulForget S.ringCatSheaf).map_injective
      (preQuotProj_comp_unit_comp_coforkDesc 𝒜 ℐ n s))
    (fun s m hm => (quotHomEquiv 𝒜 ℐ n s.pt).injective (by
      change PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n) ≫ m.val =
        PresheafOfModules.sheafifyUnit (𝟙 S.ringCatSheaf.obj) (preQuotPiece 𝒜 ℐ n) ≫
          (coforkDesc 𝒜 ℐ n s).val
      refine Eq.trans ?_ (unit_comp_coforkDesc 𝒜 ℐ n s).symm
      refine DCAG.quot_hom_ext (ℐ.piece n).ι.val ?_
      refine Eq.trans ?_ (DCAG.quotπ_comp_quotDesc _ _ _).symm
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun φ : 𝒜.piece n ⟶ s.pt => φ.val) hm)))

end Cokernel

/-- Quasi-coherence of the pieces of `𝒜/ℐ`, when the pieces of `ℐ` are quasi-coherent: the
degree-`n` piece is a cokernel of a morphism of quasi-coherent modules. -/
theorem isQuasicoherentQuotPieces
    (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent) :
    IsQuasicoherentQuotPieces 𝒜 ℐ := by
  intro n
  have := hℐ n
  exact (_root_.SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (ℐ.piece n).ι)
      (quotMkAppIsColimit 𝒜 ℐ n))
    (DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel (ℐ.piece n).ι)

/-! ### The short exact sequence, and the quotient homomorphism on affine sections -/

/-- The short complex `ℐ_n ⟶ 𝒜_n ⟶ (𝒜/ℐ)_n`. -/
def quotShortComplex (n : ℤ) : ShortComplex S.Modules :=
  ShortComplex.mk (ℐ.piece n).ι (quotMkApp 𝒜 ℐ n) (ι_comp_quotMkApp 𝒜 ℐ n)

/-- The degree-`n` component of the quotient homomorphism is an epimorphism: it is a cokernel
projection. -/
theorem epi_quotMkApp (n : ℤ) : Epi (quotMkApp 𝒜 ℐ n) :=
  ⟨fun _ _ huv => Cofork.IsColimit.hom_ext (quotMkAppIsColimit 𝒜 ℐ n) huv⟩

/-- `ℐ_n ⟶ 𝒜_n ⟶ (𝒜/ℐ)_n` is short exact. -/
theorem shortExact_quotShortComplex (n : ℤ) : (quotShortComplex 𝒜 ℐ n).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (quotMkAppIsColimit 𝒜 ℐ n)
  mono_f := inferInstanceAs (Mono (ℐ.piece n).ι)
  epi_g := epi_quotMkApp 𝒜 ℐ n

/-- The quotient homomorphism is surjective on the sections over an affine open, when the pieces of
`ℐ` are quasi-coherent. -/
theorem surjective_quotMkApp_app (n : ℤ)
    (hℐn : ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent)
    (U : S.Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((quotMkApp 𝒜 ℐ n).app U) :=
  have : (quotShortComplex 𝒜 ℐ n).X₁.IsQuasicoherent := hℐn
  DCAG.SectionEpiAffine.surjective_app_of_shortExact _ (shortExact_quotShortComplex 𝒜 ℐ n) U hU

/-! ### The relative Proj of the quotient is a closed subscheme of the relative Proj -/

/-- The quotient homomorphism is degreewise surjective on the sections over the affine opens of the
base. -/
theorem surjectiveOnAffineSections_quotMk
    (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent) :
    ProjBundleSurjection.SurjectiveOnAffineSections (quotMk 𝒜 ℐ hqc) :=
  fun U hU n => surjective_quotMkApp_app 𝒜 ℐ (n : ℤ) (hℐ (n : ℤ)) U hU

/-- The canonical morphism `Proj_S(𝒜/ℐ) ⟶ Proj_S(𝒜)`. -/
def quotAmbientHom
    (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent) :
    (relativeProj (quotSheafGradedAlgebra 𝒜 ℐ hqc)).scheme ⟶ (relativeProj 𝒜).scheme :=
  ProjBundleSurjection.map (surjectiveOnAffineSections_quotMk 𝒜 ℐ hqc hℐ)

/-- `Proj_S(𝒜/ℐ)` is a closed subscheme of `Proj_S(𝒜)`. -/
theorem isClosedImmersion_quotAmbientHom
    (hℐ : ∀ n : ℤ, ((ℐ.piece n).toSheafOfModules : S.Modules).IsQuasicoherent) :
    IsClosedImmersion (quotAmbientHom 𝒜 ℐ hqc hℐ) :=
  ProjBundleSurjection.isClosedImmersion_map _

/-! ### The kernel of the quotient homomorphism -/

/-- The inclusion of the ideal is a kernel of the quotient homomorphism. -/
def ιIsKernel (n : ℤ) :
    IsLimit (KernelFork.ofι (ℐ.piece n).ι (ι_comp_quotMkApp 𝒜 ℐ n)) :=
  letI : Mono (quotShortComplex 𝒜 ℐ n).f := (inferInstance : Mono (ℐ.piece n).ι)
  (shortExact_quotShortComplex 𝒜 ℐ n).exact.fIsKernel

/-- The sectionwise kernel of the quotient homomorphism is killed by it. -/
theorem kernelSubmodule_ι_comp_quotMkApp (n : ℤ) :
    (DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)).ι ≫ quotMkApp 𝒜 ℐ n = 0 := by
  ext U x
  exact (AlgebraicGeometry.mem_kernelSubmodule_iff (quotMkApp 𝒜 ℐ n) U.unop
    ((DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)).ι.val.app U x)).1
    (ι_app_mem (DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)) U.unop x)

/-- A local section of `𝒜_n` dies in `(𝒜/ℐ)_n` exactly when it lies in `ℐ_n`, over every open of the
base. -/
theorem quotMkApp_app_eq_zero_iff (n : ℤ) (U : S.Opens) (a : Γ(𝒜.piece n, U)) :
    (quotMkApp 𝒜 ℐ n).app U a = 0 ↔ a ∈ (ℐ.piece n).toSubmodule.obj (op U) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := (mem_iff_exists_ι_app _ U a).1
      ((AlgebraicGeometry.mem_kernelSubmodule_iff (quotMkApp 𝒜 ℐ n) U a).2 h)
    have hfac := (ιIsKernel 𝒜 ℐ n).fac
      (KernelFork.ofι (DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)).ι
        (kernelSubmodule_ι_comp_quotMkApp 𝒜 ℐ n)) WalkingParallelPair.zero
    refine (mem_iff_exists_ι_app _ U _).2
      ⟨((ιIsKernel 𝒜 ℐ n).lift
        (KernelFork.ofι (DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)).ι
          (kernelSubmodule_ι_comp_quotMkApp 𝒜 ℐ n))).val.app (op U) x, ?_⟩
    exact congrArg
      (fun φ : (DCAG.Algebraization.kernelSubmodule (quotMkApp 𝒜 ℐ n)).toSheafOfModules
        ⟶ 𝒜.piece n => φ.val.app (op U) x) hfac
  · obtain ⟨x, rfl⟩ := (mem_iff_exists_ι_app _ U a).1 h
    exact congrArg
      (fun φ : (ℐ.piece n).toSheafOfModules ⟶ (quotSheafAlgebra 𝒜 ℐ).piece n =>
        φ.val.app (op U) x) (ι_comp_quotMkApp 𝒜 ℐ n)

end DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

end
