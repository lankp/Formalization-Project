/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/SheafHomQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentOverEquiv

/-!
# The sheaf Hom from a module of finite presentation is quasi-coherent

## Main definitions

* `DCAG.AlgebraicGeometry.InternalHomModules.sheafHomModules`: the sheaf Hom of two modules on a
  scheme
* `DCAG.AlgebraicGeometry.InternalHomModules.sheafHomOverIso`: its restriction to an open is the
  sheaf Hom of the restrictions.

## Main results

* `DCAG.AlgebraicGeometry.InternalHomModules.exists_sheafHomModules_over_iso_kernel`: if `F` is of
  finite presentation, then the sheaf Hom from `F` to `H` is locally the kernel of a map between
  finite sums of copies of `H`; the first assertion of [Stacks, Tag 01CQ] on a scheme.
* `DCAG.AlgebraicGeometry.InternalHomModules.isQuasicoherent_sheafHomModules`: it is quasi-coherent
  if `H` is.

## References

* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry DCAG.SheafOfModules.InternalHom
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf schemeRingedSite)

universe u

namespace DCAG.AlgebraicGeometry.InternalHomModules

variable {X : Scheme.{u}}

/-- The sheaf Hom of two modules on a scheme. Its sections over `U` are the morphisms
`F|_U ⟶ H|_U`. -/
@[ega "0 5.4.2", ega "IV 18.5.1"]
def sheafHomModules (F H : X.Modules) : X.Modules where
  val := internalHom X.sheaf.obj F.val H.val
  isSheaf := internalHom_isSheaf X.sheaf.obj F.val H.val H.isSheaf

/-- The restriction of the sheaf Hom to an open `U` is the sheaf Hom of the restrictions, on the
slice site over `U` ([Stacks, Tag 0E8H]). -/
def sheafHomOverIso (X : Scheme.{u}) (U : X.Opens) (F H : X.Modules) :
    (sheafHomModules F H).over U ≅
      (internalHomSecondFunctor ((Opens.grothendieckTopology ↥X).over U)
        (X.sheaf.over U) (F.over U)).obj (H.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (internalHomOverIso (schemeRingedSite X) U F H)

section MonoidalClosed

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory SheafOfModules.monoidalClosed

/-- The restriction of `H` to the slice site over `U`, as a module over its structure sheaf. It is
an abbreviation that only changes the ring sheaf in the type, which instance search needs. -/
abbrev sliceTarget (X : Scheme.{u}) (U : X.Opens) (H : X.Modules) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)) :=
  H.over U

/-- The functor of internal Homs to the restriction of `H` on the slice site over `U`. It is an
abbreviation, so that the lemmas on `MonoidalClosed.internalHom` apply. -/
abbrev sliceHom (X : Scheme.{u}) (U : X.Opens) (H : X.Modules) :
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)))ᵒᵖ ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)) :=
  MonoidalClosed.internalHom.flip.obj (sliceTarget X U H)

/-- The restriction of the sheaf Hom to an open `U` is the internal Hom of the restrictions in the
monoidal closed structure. -/
def sheafHomOverIhomIso (X : Scheme.{u}) (U : X.Opens) (F H : X.Modules) :
    (sheafHomModules F H).over U ≅ (sliceHom X U H).obj (op (F.over U)) :=
  sheafHomOverIso X U F H ≪≫
    (ihomIsoInternalHom (X.sheaf.over U) (F.over U) (sliceTarget X U H)).symm

/-- The internal Hom from a free module of rank `k` to the restriction of `H` is a sum of `k` copies
of it. -/
@[ega "0 5.4.2" "Hom_{O}(O^n,G) ≅ G^n"]
def sliceHomFreeIsoSigma (X : Scheme.{u}) (U : X.Opens) (H : X.Modules) {ι : Type u}
    {k : ℕ} (e : ι ≃ Fin k) :
    (sliceHom X U H).obj (op (SheafOfModules.free (R := X.ringCatSheaf.over U) ι)) ≅
      ∐ fun _ : Fin k ↦ sliceTarget X U H :=
  ihomCoproductIsoProduct (X.sheaf.over U) (sliceTarget X U H)
      (fun _ : ι ↦ SheafOfModules.unit (X.ringCatSheaf.over U)) ≪≫
    Pi.whiskerEquiv (g := fun _ : Fin k ↦ sliceTarget X U H) e
      (fun _ ↦ (ihomUnitIso (X.sheaf.over U) (sliceTarget X U H)).symm) ≪≫
    (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _

/-- For a presentation of `F` on the slice site over `U`, the restriction of the sheaf Hom from `F`
to `H` is the kernel of a map between the internal Homs from the two free modules. -/
private theorem exists_over_iso_kernel_sliceHom (F H : X.Modules) (U : X.Opens)
    (P : (F.over U).Presentation) :
    ∃ d : (sliceHom X U H).obj
          (op (SheafOfModules.free (R := X.ringCatSheaf.over U) P.generators.I)) ⟶
        (sliceHom X U H).obj
          (op (SheafOfModules.free (R := X.ringCatSheaf.over U) P.relations.I)),
      Nonempty ((sheafHomModules F H).over U ≅ kernel d) :=
  ⟨_, ⟨sheafHomOverIhomIso X U F H ≪≫
    ihomCokernelIsoKernel (X.sheaf.over U) _ P.isColimit⟩⟩

/-- For a presentation of `F` on the slice site over `U` with `n` generators and `m` relations, the
restriction of the sheaf Hom from `F` to `H` is the kernel of a map between sums of copies of `H`.
-/
private theorem exists_over_iso_kernel_of_presentation (F H : X.Modules) (U : X.Opens)
    (P : (F.over U).Presentation) {m n : ℕ} (eg : P.generators.I ≃ Fin n)
    (er : P.relations.I ≃ Fin m) :
    ∃ f : (∐ fun _ : Fin n ↦ sliceTarget X U H) ⟶ (∐ fun _ : Fin m ↦ sliceTarget X U H),
      Nonempty ((sheafHomModules F H).over U ≅ kernel f) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_over_iso_kernel_sliceHom F H U P
  exact ⟨(sliceHomFreeIsoSigma X U H eg).inv ≫ d ≫ (sliceHomFreeIsoSigma X U H er).hom,
    ⟨e ≪≫ kernel.mapIso d _ (sliceHomFreeIsoSigma X U H eg) (sliceHomFreeIsoSigma X U H er)
      (Iso.hom_inv_id_assoc _ _).symm⟩⟩

end MonoidalClosed

/-- Let `F` be of finite presentation. Every point has an open neighbourhood on which the sheaf Hom
from `F` to `H` is the kernel of a map between finite sums of copies of `H`. -/
theorem exists_sheafHomModules_over_iso_kernel (F H : X.Modules) (hF : F.IsFinitePresentation)
    (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∃ m n : ℕ,
      ∃ f : (∐ fun _ : Fin m ↦ H.over U) ⟶ (∐ fun _ : Fin n ↦ H.over U),
        Nonempty ((sheafHomModules F H).over U ≅ kernel f) := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  obtain ⟨i, hxU⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  have hPfin : (q.presentation i).IsFinite := hq.isFinite_presentation i
  have : Finite (q.presentation i).generators.I :=
    SheafOfModules.GeneratingSections.IsFiniteType.finite
  have : Finite (q.presentation i).relations.I :=
    SheafOfModules.GeneratingSections.IsFiniteType.finite
  obtain ⟨n, ⟨eg⟩⟩ := Finite.exists_equiv_fin (q.presentation i).generators.I
  obtain ⟨m, ⟨er⟩⟩ := Finite.exists_equiv_fin (q.presentation i).relations.I
  exact ⟨q.X i, hxU, n, m,
    exists_over_iso_kernel_of_presentation F H (q.X i) (q.presentation i) eg er⟩

/-- The sheaf Hom from a module of finite presentation to a quasi-coherent module is
quasi-coherent. -/
@[stacks 01LA "the section's item (10): the internal hom from a module of finite presentation into
a quasi-coherent module is quasi-coherent"]
theorem isQuasicoherent_sheafHomModules (F H : X.Modules)
    (hF : F.IsFinitePresentation) [H.IsQuasicoherent] :
    (sheafHomModules F H).IsQuasicoherent := by
  choose U hxU m n f e using exists_sheafHomModules_over_iso_kernel F H hF
  refine DCAG.Modules.isQuasicoherent_of_restrict _ U ?_ fun x ↦ ?_
  · exact le_antisymm le_top fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩
  · exact DCAG.Modules.isQuasicoherent_restrict_of_slice (U x) _ (e x).some
      (DCAG.Modules.isQuasicoherent_overEquiv_kernel (U x) (f x)
        (DCAG.Modules.isQuasicoherent_overEquiv_sigma (U x) H (m x))
        (DCAG.Modules.isQuasicoherent_overEquiv_sigma (U x) H (n x)))

end DCAG.AlgebraicGeometry.InternalHomModules
