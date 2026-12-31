/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleDualEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.Categories.Monoidal.RigidAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The dual of an invertible sheaf of modules on a ringed site

## Main definitions

* `DCAG.SheafOfModules.piUnitIsoFree`: a finite product of copies of the structure sheaf is a finite
  free sheaf of modules.
* `DCAG.SheafOfModules.retractFreeOfIsSplitMono`: a split monomorphism into a finite product of
  copies of the structure sheaf is a retract onto a finite free sheaf of modules.
* `DCAG.SheafOfModules.InvertibleSummandIndex`: the canonical index type of the finite free
  splittings of a sheaf of modules: the pairs `(V, n)` of an object of the site and a rank such that
  `L|_V` is a retract of the free sheaf of `𝒪|_V`-modules on `n` generators.
* `DCAG.SheafOfModules.invertibleSummandObj`: the object of the site on which a member of
  `DCAG.SheafOfModules.InvertibleSummandIndex` splits `L`.
* `DCAG.SheafOfModules.invertibleSummandRank`: the rank of the free sheaf of modules onto which a
  member of `DCAG.SheafOfModules.InvertibleSummandIndex` splits `L`.
* `DCAG.SheafOfModules.invertibleSummandRetract`: a splitting of `L|_V` onto a finite free sheaf of
  modules, for a member of `DCAG.SheafOfModules.InvertibleSummandIndex`.
* `DCAG.SheafOfModules.exactPairingDualSheafOfIsInvertible`: the dual of an invertible sheaf of
  modules is a left dual of it.
* `DCAG.SheafOfModules.Invertible.tensorInverseIsoDualSheaf`: a tensor inverse of an invertible
  sheaf of modules is isomorphic to its dual.

## Main results

* `DCAG.SheafOfModules.coversTop_invertibleSummandObj`: the objects carrying a finite free splitting
  of an invertible sheaf of modules cover the final object of the site.
* `DCAG.SheafOfModules.Invertible.isIso_evaluation`: the evaluation `L^∨ ⊗ L ⟶ 𝒪` of an invertible
  sheaf of modules is an isomorphism.

## References

* [Stacks Project, Tag 040A](https://stacks.math.columbia.edu/tag/040A)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace DCAG.SheafOfModules

section FiniteFree

universe t v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] {K : GrothendieckTopology D}
  [HasWeakSheafify K AddCommGrpCat.{t}] [K.WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- A finite product of copies of the structure sheaf is a finite free sheaf of modules. -/
noncomputable def piUnitIsoFree (R : Sheaf K RingCat.{t}) (n : ℕ) :
    (∏ᶜ fun _ : Fin n ↦ SheafOfModules.unit R) ≅
      SheafOfModules.free (R := R) (ULift.{t} (Fin n)) :=
  have := HasBiproduct.of_hasProduct (fun _ : ULift.{t} (Fin n) ↦ SheafOfModules.unit R)
  Pi.whiskerEquiv (f := fun _ : Fin n ↦ SheafOfModules.unit R)
      (g := fun _ : ULift.{t} (Fin n) ↦ SheafOfModules.unit R)
      Equiv.ulift.symm (fun _ ↦ Iso.refl _) ≪≫
    (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _

/-- A split monomorphism into a finite product of copies of the structure sheaf is a retract onto a
finite free sheaf of modules. -/
noncomputable def retractFreeOfIsSplitMono {R : Sheaf K RingCat.{t}}
    {M : SheafOfModules.{t} R} {n : ℕ}
    (s : M ⟶ ∏ᶜ fun _ : Fin n ↦ SheafOfModules.unit R) [IsSplitMono s] :
    Retract M (SheafOfModules.free (R := R) (ULift.{t} (Fin n))) where
  i := s ≫ (piUnitIsoFree R n).hom
  r := (piUnitIsoFree R n).inv ≫ retraction s
  retract := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact IsSplitMono.id s

end FiniteFree

section RingedSite

universe v u

attribute [local instance] Strict.monoidalCategory Strict.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{max u v}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (L : SheafOfModules.{max u v} (TensorSheafification.structureSheaf 𝒪 h𝒪))

/-- The canonical index type of the finite free splittings of a sheaf of modules: the pairs `(V, n)`
of an object of the site and a rank such that `L|_V` is a retract of the free sheaf of
`𝒪|_V`-modules on `n` generators. -/
def InvertibleSummandIndex : Type u :=
  {p : C × ℕ // Nonempty (Retract (L.over p.1)
    (SheafOfModules.free (R := (TensorSheafification.structureSheaf 𝒪 h𝒪).over p.1)
      (ULift.{max u v} (Fin p.2))))}

variable {𝒪 h𝒪 L}

/-- The object of the site on which a member of `DCAG.SheafOfModules.InvertibleSummandIndex` splits
`L`. -/
def invertibleSummandObj (k : InvertibleSummandIndex 𝒪 h𝒪 L) : C := k.1.1

/-- The rank of the free sheaf of modules onto which a member of
`DCAG.SheafOfModules.InvertibleSummandIndex` splits `L`. -/
def invertibleSummandRank (k : InvertibleSummandIndex 𝒪 h𝒪 L) : ℕ := k.1.2

/-- A splitting of `L|_V` onto a finite free sheaf of modules, for a member of
`DCAG.SheafOfModules.InvertibleSummandIndex`. -/
noncomputable def invertibleSummandRetract (k : InvertibleSummandIndex 𝒪 h𝒪 L) :
    Retract (L.over (invertibleSummandObj k))
      (SheafOfModules.free
        (R := (TensorSheafification.structureSheaf 𝒪 h𝒪).over (invertibleSummandObj k))
        (ULift.{max u v} (Fin (invertibleSummandRank k)))) :=
  k.2.some

variable (𝒪 h𝒪 L)

/-- The objects carrying a finite free splitting of an invertible sheaf of modules cover the final
object of the site. -/
theorem coversTop_invertibleSummandObj [IsInvertible 𝒪 h𝒪 L] :
    J.CoversTop (invertibleSummandObj (𝒪 := 𝒪) (h𝒪 := h𝒪) (L := L)) := by
  intro W
  obtain ⟨I, V, f, hcov, hret⟩ := exists_cover_isDirectSummand_finiteFree h𝒪 L W
  refine J.superset_covering ((Sieve.ofArrows_le_ofObjects V f).trans
    (Sieve.ofObjects_mono ?_)) hcov
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, s, hs⟩ := hret i
  exact ⟨⟨(V i, n), ⟨retractFreeOfIsSplitMono s⟩⟩, rfl⟩

/-- The dual of an invertible sheaf of modules is a left dual of it. -/
@[instance_reducible]
noncomputable def exactPairingDualSheafOfIsInvertible [IsInvertible 𝒪 h𝒪 L] :
    ExactPairing L (dualSheaf 𝒪 h𝒪 L) :=
  exactPairingDualSheafOfRetract 𝒪 h𝒪 L (coversTop_invertibleSummandObj 𝒪 h𝒪 L)
    (I := fun k ↦ ULift.{max u v} (Fin (invertibleSummandRank k))) invertibleSummandRetract

namespace Invertible

/-- The evaluation `L^∨ ⊗ L ⟶ 𝒪` of an invertible sheaf of modules is an isomorphism. -/
@[stacks 01CT "evaluation", stacks 040A "part (2)", ega "0 5.4.3" "more general"]
theorem isIso_evaluation [IsInvertible 𝒪 h𝒪 L] : IsIso (evaluation 𝒪 h𝒪 L) := by
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit L).mp ‹IsInvertible 𝒪 h𝒪 L›
  have e' : L ⊗ N ≅
      𝟙_ (SheafOfModules.{max u v} (TensorSheafification.structureSheaf 𝒪 h𝒪)) := e
  have hequiv : (MonoidalCategory.tensorRight L).IsEquivalence :=
    (MonoidalCategory.HasInverse.ofBraided e').tensorRightEquivalence.isEquivalence_functor
  exact @ExactPairing.isIso_evaluation _ _ _ L (dualSheaf 𝒪 h𝒪 L)
    (exactPairingDualSheafOfIsInvertible 𝒪 h𝒪 L) hequiv

/-- **The dual of an invertible module is invertible.** The dual `L^∨ = SheafHom(L, 𝒪)` of an
invertible sheaf of `𝒪`-modules is again invertible: the evaluation pairing is an isomorphism
`L^∨ ⊗_𝒪 L ≅ 𝒪`, so `L^∨` has a tensor inverse ([Stacks, Tags 040A and 01CT], part (2) of each). -/
@[stacks 01CT "dual_invertible", stacks 040A "part (2)"]
theorem isInvertible_dualSheaf [IsInvertible 𝒪 h𝒪 L] :
    IsInvertible 𝒪 h𝒪 (dualSheaf 𝒪 h𝒪 L) := by
  have := isIso_evaluation 𝒪 h𝒪 L
  have e : (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
        ((dualSheaf 𝒪 h𝒪 L))).obj (L)) ≅
      SheafOfModules.unit (TensorSheafification.structureSheaf 𝒪 h𝒪) :=
    asIso (evaluation 𝒪 h𝒪 L)
  exact (isInvertible_iff_exists_tensor_iso_unit (dualSheaf 𝒪 h𝒪 L)).mpr ⟨L, ⟨e⟩⟩

/-- A tensor inverse of an invertible sheaf of modules is isomorphic to its dual. -/
@[stacks 0B8N "(c)", stacks 0B8K "the tensor inverse is the dual", sga "6 VIII 3.5" "partial"]
noncomputable def tensorInverseIsoDualSheaf
    (N : SheafOfModules.{max u v} (TensorSheafification.structureSheaf 𝒪 h𝒪))
    (e : ((Tensor.sheafTensor
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj L).obj N ≅
      SheafOfModules.unit (TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    N ≅ dualSheaf 𝒪 h𝒪 L := by
  have e' : L ⊗ N ≅
      𝟙_ (SheafOfModules.{max u v} (TensorSheafification.structureSheaf 𝒪 h𝒪)) := e
  haveI : IsInvertible 𝒪 h𝒪 L := (isInvertible_iff_exists_tensor_iso_unit L).mpr ⟨N, ⟨e⟩⟩
  have hev : dualSheaf 𝒪 h𝒪 L ⊗ L ≅
      𝟙_ (SheafOfModules.{max u v} (TensorSheafification.structureSheaf 𝒪 h𝒪)) :=
    @asIso _ _ _ _ (evaluation 𝒪 h𝒪 L) (isIso_evaluation 𝒪 h𝒪 L)
  exact MonoidalCategory.HasInverse.invIso (MonoidalCategory.HasInverse.ofBraided e')
    { inv := dualSheaf 𝒪 h𝒪 L
      isoLeft := β_ L (dualSheaf 𝒪 h𝒪 L) ≪≫ hev
      isoRight := hev }

end Invertible

end RingedSite

end DCAG.SheafOfModules

end
