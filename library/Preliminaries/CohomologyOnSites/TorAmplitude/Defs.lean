/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/Defs.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/BoundedBelowFlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the notion for `[a, ∞)` from the
second file; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Tor-amplitude on a ringed site

Let `(C, O)` be a ringed site and `E` an object of `D(O)`. The tor-amplitude of `E` lies in `[a, b]`
if `H^i(E ⊗^L F) = 0` for every `O`-module `F` and every `i ∉ [a, b]`. The derived tensor product is
a variable `T` of type `DCAG.SheafOfModules.DerivedTensorProduct X`.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude`: tor-amplitude in `[a, b]`.
* `DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitudeGE`: tor-amplitude in `[a, ∞)`.
* `DCAG.SheafOfModules.DerivedTensorProduct.HasFiniteTorDimension`: tor-amplitude in some `[a, b]`.

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, v, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- The functor `E ↦ E ⊗^L F` for a module `F`. -/
noncomputable abbrev tensorModule (T : DerivedTensorProduct.{u, v, w, d} X)
    (F : RingedSite.Modules.{u, v, w} X) :
    RingedSite.DerivedModules.{u, v, w, d} X ⥤ RingedSite.DerivedModules.{u, v, w, d} X :=
  T.tensor.flip.obj ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj F)

/-- The object `E` of `D(O)` has tor-amplitude in `[a, b]`: `H^i(E ⊗^L F) = 0` for all modules `F`
and all `i ∉ [a, b]`. -/
@[stacks 08FZ "tor amplitude in an interval",
  sga "6 I 5.2" "Tor-amp(F) ⊂ [m,n]",
  sga "4½ Rapport 4.5" "sheaf tor-dimension ≤ r", sga "4 XVII 4.1.9" "(i)"]
def HasTorAmplitude
    (T : DerivedTensorProduct.{u, v, w, d} X) (E : RingedSite.DerivedModules.{u, v, w, d} X)
    (a b : ℤ) : Prop :=
  ∀ (F : RingedSite.Modules.{u, v, w} X) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj
      ((T.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj F)))

/-- The complement of an interval. -/
private theorem notMem_Icc_iff_lt_or_lt {a b i : ℤ} : i ∉ Set.Icc a b ↔ i < a ∨ b < i := by
  simp only [Set.mem_Icc, not_and_or, not_le]

/-- The definition with the two conditions `i < a` and `b < i`. -/
theorem hasTorAmplitude_iff_lt_or_lt (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) :
    HasTorAmplitude T E a b ↔
      ∀ (F : RingedSite.Modules.{u, v, w} X) (i : ℤ), i < a ∨ b < i →
        IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj
          ((T.tensor.obj E).obj
            ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj F))) := by
  simp only [HasTorAmplitude, notMem_Icc_iff_lt_or_lt]

/-- The tor-amplitude depends only on the isomorphism class. -/
theorem HasTorAmplitude.of_iso {T : DerivedTensorProduct.{u, v, w, d} X}
    {E E' : RingedSite.DerivedModules.{u, v, w, d} X} (e : E ≅ E') {a b : ℤ}
    (h : HasTorAmplitude T E a b) : HasTorAmplitude T E' a b := fun F i hi ↦
  (h F i hi).of_iso
    ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).mapIso
      ((T.tensor.mapIso e).app
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj F)).symm)

/-- A tor-amplitude in `[a, b]` is one in every larger interval. -/
theorem HasTorAmplitude.mono {T : DerivedTensorProduct.{u, v, w, d} X}
    {E : RingedSite.DerivedModules.{u, v, w, d} X} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (h : HasTorAmplitude T E a b) : HasTorAmplitude T E a' b' := fun F i hi ↦
  h F i (by rw [notMem_Icc_iff_lt_or_lt] at hi ⊢; lia)

/-- The object `E` of `D(O)` has tor-amplitude in `[a, ∞)`: `H^i(E ⊗^L F) = 0` for all modules `F`
and all `i < a`. -/
def HasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a : ℤ) : Prop :=
  ∀ (F : RingedSite.Modules.{u, v, w} X) (i : ℤ), i < a →
    IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj
      ((T.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj F)))

/-- A tor-amplitude in `[a, b]` is one in `[a, ∞)`. -/
theorem hasTorAmplitudeGE_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hE : HasTorAmplitude T E a b) :
    HasTorAmplitudeGE T E a :=
  fun F i hi ↦ hE F i (Set.notMem_Icc_of_lt hi)

/-- The tor-amplitude in `[a, ∞)` depends only on the isomorphism class. -/
theorem HasTorAmplitudeGE.of_iso {T : DerivedTensorProduct.{u, v, w, d} X}
    {E E' : RingedSite.DerivedModules.{u, v, w, d} X} {a : ℤ} (hE : HasTorAmplitudeGE T E a)
    (e : E' ≅ E) : HasTorAmplitudeGE T E' a := fun F i hi ↦
  (hE F i hi).of_iso ((T.tensorModule F ⋙ DerivedCategory.homologyFunctor _ i).mapIso e)

/-- The object `E` of `D(O)` has finite tor-dimension: it has tor-amplitude in some `[a, b]`. -/
@[stacks 08FZ "finite tor dimension",
  sga "6 I 5.2" "finite flat amplitude",
  sga "4½ Rapport 4.5" "sheaf case, finite"]
def HasFiniteTorDimension (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude T E a b

/-- In the definition of finite tor-dimension one can take `a ≤ b`. -/
theorem hasFiniteTorDimension_iff (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) :
    HasFiniteTorDimension T E ↔ ∃ a b : ℤ, a ≤ b ∧ HasTorAmplitude T E a b := by
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨min a b, max a b, min_le_max, fun F i hi ↦ h F i ?_⟩,
    fun ⟨a, b, _, h⟩ ↦ ⟨a, b, h⟩⟩
  simp only [notMem_Icc_iff_lt_or_lt] at hi ⊢
  lia

end DCAG.SheafOfModules.DerivedTensorProduct

end
