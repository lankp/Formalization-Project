/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomCoherent/LocalKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Preliminaries.ModulesOnSites.InternalHomCoherent.FirstVariable
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.Tags.StacksAttribute

/-!
# The local kernel description of an internal Hom

## Main definitions

* `DCAG.SheafOfModules.InternalHom.unitInternalHomFunctorIso`: Internal Hom out of the structure
  sheaf is the identity functor.
* `DCAG.SheafOfModules.InternalHom.unitInternalHomIso`: `Hom_𝒪(𝒪, G) ≅ G` for presheaves of modules.
* `DCAG.SheafOfModules.InternalHom.unitSheafInternalHomIso`: `SheafHom(𝒪, G) ≅ G`: the presheaf
  statement `unitInternalHomIso`, carried to sheaves of modules along the fully faithful forgetful
  functor.
* `DCAG.SheafOfModules.InternalHom.freeSheafInternalHomIso`: `SheafHom(𝒪^{⊕ I}, G) ≅ ∐_{i ∈ I} G`
  for a finite index type.
* `DCAG.SheafOfModules.InternalHom.presentationSheafInternalHomIso`: a presentation of `F` exhibits
  `SheafHom(F, G)` as a kernel.
* `DCAG.SheafOfModules.InternalHom.sheafInternalHomOverIso`: the internal hom commutes with
  localization.
* `DCAG.SheafOfModules.InternalHom.spaceRingedSite`: a ringed space read as a ringed site: the site
  of its opens, with its structure sheaf.

## Main results

* `DCAG.SheafOfModules.InternalHom.exists_isoKernel_sheafInternalHom`: `SheafHom(F, G)` is a kernel
  of a map between finite direct sums of copies of `G`, for `F` carrying a global finite
  presentation.
* `DCAG.SheafOfModules.InternalHom.exists_isFinite_presentation_of_mem`: a module of finite
  presentation admits, around every point, an open neighbourhood on which it has a finite
  presentation.
* `DCAG.SheafOfModules.InternalHom.exists_locally_isoKernel_sheafInternalHom`: for `F` of finite
  presentation, the internal hom from `F` to `G` is locally the kernel of a morphism between finite
  sums of copies of `G`.

## References

* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open DCAG (ringPresheaf)
open TopologicalSpace
open DCAG.PresheafOfModules.InternalHom

namespace DCAG.SheafOfModules.InternalHom

universe u

/-! ### Internal Hom out of the structure sheaf -/

section Presheaf

variable {C : Type u} [Category.{u} C] (O : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Internal Hom out of the structure sheaf is the identity functor. -/
def unitInternalHomFunctorIso :
    𝟭 (PresheafOfModules.{u} (ringPresheaf O)) ≅
      internalHomSecondFunctor.{u, u, u, u} O (PresheafOfModules.unit (ringPresheaf O)) :=
  Adjunction.rightAdjointUniq Adjunction.id
    ((presheafTensorHomAdjunction O (PresheafOfModules.unit (ringPresheaf O))).ofNatIsoLeft
      (rightUnitorNatIso (PresheafOfModules.{u} (ringPresheaf O))))

/-- `Hom_𝒪(𝒪, G) ≅ G` for presheaves of modules. -/
def unitInternalHomIso (G : PresheafOfModules.{u} (ringPresheaf O)) :
    internalHom O (PresheafOfModules.unit (ringPresheaf O)) G ≅ G :=
  ((unitInternalHomFunctorIso O).app G).symm

end Presheaf

/-! ### Internal Hom out of a finite free module -/

section FiniteFree

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- `SheafHom(𝒪, G) ≅ G`: the presheaf statement `unitInternalHomIso`, carried to sheaves of modules
along the fully faithful forgetful functor. -/
def unitSheafInternalHomIso (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    sheafInternalHom X (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) G ≅
      G :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso (unitInternalHomIso X.O.obj G.val)

/-- `SheafHom(𝒪^{⊕ I}, G) ≅ ∐_{i ∈ I} G` for a finite index type. -/
def freeSheafInternalHomIso (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (I : Type u) [Finite I] :
    sheafInternalHom X (_root_.SheafOfModules.free I) G ≅
      ∐ (fun _ : I ↦ G) :=
  let _ : HasBiproduct (fun _ : I ↦ G) := HasBiproduct.of_hasProduct _
  (PreservesCoproduct.iso (internalHomFirstFunctor X G)
        (fun _ : I ↦
          _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).unop.symm ≪≫
    (opProductIsoCoproduct (fun _ : I ↦
      sheafInternalHom X
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) G)).unop ≪≫
    Pi.mapIso (fun _ ↦ unitSheafInternalHomIso X G) ≪≫
    (biproduct.isoProduct (fun _ : I ↦ G)).symm ≪≫
    biproduct.isoCoproduct (fun _ : I ↦ G)

end FiniteFree

/-! ### The kernel description from a global presentation -/

section Presentation

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- A presentation of `F` exhibits `SheafHom(F, G)` as a kernel. -/
def presentationSheafInternalHomIso
    {F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (P : F.Presentation) :
    sheafInternalHom X F G ≅
      kernel (internalHomMapLeft X G (P.relations.π ≫ kernel.ι P.generators.π)) :=
  have hab : (P.relations.π ≫ kernel.ι P.generators.π) ≫ P.generators.π = 0 := by simp
  have he : (ShortComplex.mk _ _ hab).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    have h : kernel.lift P.generators.π (P.relations.π ≫ kernel.ι P.generators.π) hab
        = P.relations.π := by
      apply (cancel_mono (kernel.ι P.generators.π)).1
      rw [kernel.lift_ι]
    rw [h]
    infer_instance
  (CokernelCofork.IsColimit.ofπUnop _ _
    (isColimitCoforkMapOfIsColimit' (internalHomFirstFunctor X G) hab
      he.gIsCokernel)).conePointUniqueUpToIso (limit.isLimit _)

/-- `SheafHom(F, G)` is a kernel of a map between finite direct sums of copies of `G`, for `F`
carrying a global finite presentation. -/
theorem exists_isoKernel_sheafInternalHom
    {F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (P : F.Presentation)
    (hP : P.IsFinite) :
    ∃ (m n : ℕ) (f : (∐ fun _ : Fin m ↦ G) ⟶ (∐ fun _ : Fin n ↦ G)),
      Nonempty (sheafInternalHom X F G ≅ kernel f) := by
  classical
  have := hP
  let _ := Fintype.ofFinite P.generators.I
  let _ := Fintype.ofFinite P.relations.I
  let e := freeSheafInternalHomIso X G P.generators.I ≪≫
    Sigma.reindex (Fintype.equivFin P.generators.I) (fun _ ↦ G)
  let d := freeSheafInternalHomIso X G P.relations.I ≪≫
    Sigma.reindex (Fintype.equivFin P.relations.I) (fun _ ↦ G)
  refine ⟨_, _, e.inv ≫ internalHomMapLeft X G
    (P.relations.π ≫ kernel.ι P.generators.π) ≫ d.hom, ⟨?_⟩⟩
  exact presentationSheafInternalHomIso X G P ≪≫ kernel.mapIso _ _ e d (e.hom_inv_id_assoc _).symm

end Presentation

/-! ### Restriction to an open, and the local statement -/

section Local

/-- The internal hom commutes with localization. -/
def sheafInternalHomOverIso (X : RingedSite.{u, u, u}) (U : X.C)
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (sheafInternalHom X F G).over U ≅
      sheafInternalHom (X.over U) (F.over U) (G.over U) :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso (internalHomOverIso X U F G)

/-- A ringed space read as a ringed site: the site of its opens, with its structure sheaf. -/
abbrev spaceRingedSite {Y : Type u} [TopologicalSpace Y]
    (O : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}) : RingedSite.{u, u, u} where
  C := Opens Y
  J := Opens.grothendieckTopology Y
  O := O

variable {Y : Type u} [TopologicalSpace Y]
  (O : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u})

/-- A module of finite presentation admits, around every point, an open neighbourhood on which it
has a finite presentation. -/
theorem exists_isFinite_presentation_of_mem
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (spaceRingedSite O).O))
    [F.IsFinitePresentation] (y : Y) :
    ∃ U : Opens Y, y ∈ U ∧ ∃ P : (F.over U).Presentation, P.IsFinite := by
  obtain ⟨q, hq⟩ := _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  have hy : y ∈ iSup q.X := by
    have hcover : iSup q.X = ⊤ := ((Opens.coversTop_iff Y q.X).mp q.coversTop).iSup_eq_top
    rw [hcover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  exact ⟨q.X i, hi, q.presentation i, hq.isFinite_presentation i⟩

/-- For `F` of finite presentation, the internal hom from `F` to `G` is locally the kernel of a
morphism between finite sums of copies of `G`. -/
@[stacks 01CQ "local kernel presentation"]
theorem exists_locally_isoKernel_sheafInternalHom
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (spaceRingedSite O).O))
    [F.IsFinitePresentation] (y : Y) :
    ∃ U : Opens Y, y ∈ U ∧ ∃ (m n : ℕ)
      (f : (∐ fun _ : Fin m ↦ G.over U) ⟶ (∐ fun _ : Fin n ↦ G.over U)),
      Nonempty ((sheafInternalHom (spaceRingedSite O) F G).over U ≅ kernel f) := by
  obtain ⟨U, hyU, P, hP⟩ := exists_isFinite_presentation_of_mem O F y
  obtain ⟨m, n, f, ⟨e⟩⟩ :=
    exists_isoKernel_sheafInternalHom ((spaceRingedSite O).over U) (G.over U) P hP
  exact ⟨U, hyU, m, n, f, ⟨sheafInternalHomOverIso (spaceRingedSite O) U F G ≪≫ e⟩⟩

end Local

end DCAG.SheafOfModules.InternalHom

end
