/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorAlgebra.SymmetricQuotient
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherent

/-!
# Coherence of the symmetric powers of a sheaf of modules

The symmetric power `Symⁿ F` of a coherent sheaf of modules `F` on a ringed space is coherent for `n
> 0`: it is the cokernel of the map `⊕_{p < n - 1} Tⁿ(F) ⟶ Tⁿ(F)` with components `𝟙 - τ_p`, where
`τ_p` exchanges the factors `p` and `p + 1`.

## Main definitions

* `PresheafOfModules.symQuotHom`: the quotient map `Tⁿ ⟶ Symⁿ` of presheaves of modules.
* `PresheafOfModules.slotRelHom`: the endomorphism `𝟙 - τ_p` of `Tⁿ`.
* `PresheafOfModules.relHom`: the map from the coproduct of `n - 1` copies of `Tⁿ` to `Tⁿ`.
* `PresheafOfModules.symQuotShortComplex`: the complex `⊕ Tⁿ ⟶ Tⁿ ⟶ Symⁿ`.
* `SheafOfModules.symmetricPowerCokernelIso`: `Symⁿ F` as a cokernel.

## Main results

* `SymmetricAlgebra.algHom_mapₛₗ`, `SymPow.symMapₛₗ_symQuot`: the map from the tensor algebra to the
  symmetric algebra commutes with base change.
* `PresheafOfModules.symQuotShortComplex_exact`, `PresheafOfModules.epi_symQuotHom`: the complex is
  exact, and its second map is an epimorphism.
* `DCAG.SheafOfModules.isCoherent_symmetricPower`: the symmetric powers of positive degree are
  coherent.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w

/-! ### Base change and the canonical map to the symmetric algebra -/

namespace SymmetricAlgebra

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]

/-- The canonical map from the tensor algebra to the symmetric algebra commutes with base change. -/
theorem algHom_mapₛₗ (φ : R →+* S) (u : M →ₛₗ[φ] N) (x : TensorAlgebra R M) :
    SymmetricAlgebra.algHom S N (TensorAlgebra.mapₛₗ φ u x) =
      SymmetricAlgebra.mapₛₗ φ u (SymmetricAlgebra.algHom R M x) := by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
      rw [TensorAlgebra.mapₛₗ_algebraMap, AlgHom.commutes, AlgHom.commutes,
        SymmetricAlgebra.mapₛₗ_algebraMap]
  | ι m =>
      have h1 : SymmetricAlgebra.algHom R M (TensorAlgebra.ι R m) =
        SymmetricAlgebra.ι R M m := rfl
      have h2 : SymmetricAlgebra.algHom S N (TensorAlgebra.ι S (u m)) =
        SymmetricAlgebra.ι S N (u m) := rfl
      rw [TensorAlgebra.mapₛₗ_ι, h2, h1, SymmetricAlgebra.mapₛₗ_ι]
  | mul a b ha hb => simp only [map_mul]; rw [ha, hb]
  | add a b ha hb => simp only [map_add]; rw [ha, hb]

end SymmetricAlgebra

namespace SymPow

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]

/-- The canonical map from the tensor algebra to the symmetric algebra commutes with base change, in
degree `k`. -/
theorem symMapₛₗ_symQuot (k : ℕ) (φ : R →+* S) (u : M →ₛₗ[φ] N)
    (t : TensorAlgebra.gradedPiece R k M) :
    symMapₛₗ k φ u (TensorAlgebra.symQuot k t) =
      TensorAlgebra.symQuot k (TensorAlgebra.powMapₛₗ k φ u t) :=
  Subtype.ext (by
    rw [symMapₛₗ_coe, TensorAlgebra.coe_symQuot, TensorAlgebra.coe_symQuot,
      TensorAlgebra.powMapₛₗ_coe, SymmetricAlgebra.algHom_mapₛₗ])

end SymPow

/-! ### The sectionwise sequence of presheaves of modules -/

namespace PresheafOfModules

section Sectionwise

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

/-- The quotient map `Tᵏ ⟶ Symᵏ` on the sections over `X`. -/
def symQuotApp (k : ℕ) (X : Cᵒᵖ) :
    (tensorPow k F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (symPow k F).obj X :=
  TensorAlgebra.symQuot k

/-- The quotient map `Tᵏ ⟶ Symᵏ` of presheaves of modules. -/
def symQuotHom (k : ℕ) : tensorPow k F ⟶ symPow k F where
  app X := ModuleCat.ofHom (symQuotApp F k X)
  naturality {_ _} f := ModuleCat.hom_ext (LinearMap.ext fun t ↦
    (SymPow.symMapₛₗ_symQuot k ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) t).symm)

/-- The endomorphism `𝟙 - τ_p` of `Tᵏ` on the sections over `X`; `τ_p` exchanges the factors `p` and
`p + 1`. -/
def slotRelApp (k : ℕ) (p : Fin (k - 1)) (X : Cᵒᵖ) :
    (tensorPow k F).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X] (tensorPow k F).obj X :=
  TensorAlgebra.slotRelMap k p

/-- The endomorphism `𝟙 - τ_p` of the presheaf of modules `Tᵏ`; `τ_p` exchanges the factors `p` and
`p + 1`. -/
def slotRelHom (k : ℕ) (p : Fin (k - 1)) : tensorPow k F ⟶ tensorPow k F where
  app X := ModuleCat.ofHom (slotRelApp F k p X)
  naturality {_ _} f := ModuleCat.hom_ext (LinearMap.ext fun t ↦
    TensorAlgebra.slotRelMap_powMapₛₗ k p ((O ⋙ forget₂ _ RingCat).map f).hom
      (F.restrictₛₗ f) t)

/-- `symQuotHom` on sections is `TensorAlgebra.symQuot`. -/
theorem symQuotHom_app_apply (k : ℕ) (X : Cᵒᵖ) (t : (tensorPow k F).obj X) :
    Hom.app (symQuotHom F k) X t = TensorAlgebra.symQuot k t := rfl

/-- `slotRelHom` on sections is `TensorAlgebra.slotRelMap`. -/
theorem slotRelHom_app_apply (k : ℕ) (p : Fin (k - 1)) (X : Cᵒᵖ) (t : (tensorPow k F).obj X) :
    Hom.app (slotRelHom F k p) X t = TensorAlgebra.slotRelMap k p t := rfl

/-- The coproduct of `k - 1` copies of `Tᵏ`, the source of `relHom`. -/
abbrev relSource (k : ℕ) : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) :=
  ∐ fun _ : Fin (k - 1) ↦ tensorPow k F

/-- The map `⊕_{p < k - 1} Tᵏ ⟶ Tᵏ` with components `𝟙 - τ_p`. -/
def relHom (k : ℕ) : relSource F k ⟶ tensorPow k F :=
  Sigma.desc fun p ↦ slotRelHom F k p

/-- `relHom` on the summand `p` is `𝟙 - τ_p`. -/
theorem relHom_app_ι (k : ℕ) (p : Fin (k - 1)) (X : Cᵒᵖ) (t : (tensorPow k F).obj X) :
    Hom.app (relHom F k) X
        (Hom.app (Sigma.ι (fun _ : Fin (k - 1) ↦ tensorPow k F) p) X t) =
      TensorAlgebra.slotRelMap k p t :=
  congrArg (fun φ : tensorPow k F ⟶ tensorPow k F ↦ Hom.app φ X t)
    (Sigma.ι_comp_desc (fun p ↦ slotRelHom F k p) p)

/-- The composite of `relHom` with the quotient map `Tᵏ ⟶ Symᵏ` is zero. -/
theorem relHom_comp_symQuotHom (k : ℕ) : relHom F k ≫ symQuotHom F k = 0 :=
  Sigma.hom_ext _ _ fun p ↦ by
    rw [relHom, Sigma.ι_comp_desc_assoc, comp_zero]
    exact hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦
      TensorAlgebra.symQuot_relMap _ t)

/-- The complex `⊕ Tᵏ ⟶ Tᵏ ⟶ Symᵏ` of presheaves of modules. -/
def symQuotShortComplex (k : ℕ) :
    ShortComplex (PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat)) :=
  ShortComplex.mk (relHom F k) (symQuotHom F k) (relHom_comp_symQuotHom F k)

/-- The complex `⊕ Tᵏ ⟶ Tᵏ ⟶ Symᵏ` is exact. -/
theorem symQuotShortComplex_exact (k : ℕ) : (symQuotShortComplex F k).Exact := by
  refine exact_of_sectionwise _ fun X t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨c, hc⟩ := TensorAlgebra.exists_sum_slotRelMap t ht
    have hmem : t ∈ LinearMap.range (ModuleCat.Hom.hom (Hom.app (relHom F k) X)) := by
      rw [hc]
      exact Submodule.sum_mem _ fun p _ ↦ ⟨_, relHom_app_ι F k p X (c p)⟩
    exact hmem
  · obtain ⟨s, rfl⟩ := ht
    exact congrArg (fun φ : relSource F k ⟶ symPow k F ↦ Hom.app φ X s)
      (relHom_comp_symQuotHom F k)

/-- The quotient map `Tᵏ ⟶ Symᵏ` is an epimorphism. -/
instance epi_symQuotHom (k : ℕ) : Epi (symQuotHom F k) :=
  epi_of_surjective fun _ ↦ TensorAlgebra.surjective_symQuot k

/-- The quotient map `Tᵏ ⟶ Symᵏ` is a cokernel of `relHom`. -/
def symQuotIsCokernel (k : ℕ) :
    IsColimit (CokernelCofork.ofπ (symQuotHom F k) (relHom_comp_symQuotHom F k)) :=
  haveI : Epi (symQuotShortComplex F k).g := epi_symQuotHom F k
  (symQuotShortComplex_exact F k).gIsCokernel

/-- The cokernel of `relHom` is `Symᵏ`. -/
def cokernelRelHomIso (k : ℕ) : cokernel (relHom F k) ≅ symPow k F :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (relHom F k)) (symQuotIsCokernel F k)

end Sectionwise

end PresheafOfModules

/-! ### Sheafifying the sequence -/

namespace SheafOfModules

section Sheafify

open PresheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp))

/-- Sheafification of presheaves of modules is a left adjoint. -/
instance isLeftAdjoint_sheafification :
    (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).IsLeftAdjoint :=
  ⟨_, ⟨PresheafOfModules.sheafificationAdjunction (toRingCatMap J (𝟙 Osharp.obj))⟩⟩

/-- The symmetric power `Symⁿ` of a sheaf of modules is the cokernel of the sheafification of
`relHom`. -/
def symmetricPowerCokernelIso (A : TensorExteriorSymmetricAlgebras J G) (n : ℕ) :
    A.symmetricPower n ≅
      cokernel ((PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).map
        (relHom (valPresheaf J G) n)) :=
  symmetricPowerSheafifyIso J A n ≪≫
    ((PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).mapIso
      (cokernelRelHomIso (valPresheaf J G) n)).symm ≪≫
    PreservesCokernel.iso _ _

/-- Sheaves of modules have the colimits that presheaves of modules have. -/
theorem hasColimitsOfShape_of_presheafOfModules (K : Type*) [Category* K]
    [HasColimitsOfShape K (_root_.PresheafOfModules.{w} (toRingCat J Osharp).obj)] :
    HasColimitsOfShape K (_root_.SheafOfModules.{w} (toRingCat J Osharp)) :=
  inferInstance

/-- Sheaves of modules have finite coproducts.  Stated because the search for it is long. -/
instance hasColimitsOfShape_discrete_fin (n : ℕ) :
    HasColimitsOfShape (Discrete (Fin n)) (_root_.SheafOfModules.{w} (toRingCat J Osharp)) :=
  have : HasColimitsOfShape (Discrete (Fin n)) (_root_.PresheafOfModules.{w}
      (toRingCat J Osharp).obj) := _root_.PresheafOfModules.hasColimitsOfShape _ _
  hasColimitsOfShape_of_presheafOfModules J _

/-- The sheafification of the coproduct of `n - 1` copies of `Tⁿ` is the coproduct of `n - 1` copies
of the sheafification of `Tⁿ`. -/
def sheafifyRelSourceIso (n : ℕ) :
    (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
        (relSource (valPresheaf J G) n) ≅
      ∐ fun _ : Fin (n - 1) ↦
        (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj)).obj
          (tensorPow n (valPresheaf J G)) :=
  PreservesCoproduct.iso (PresheafOfModules.moduleSheafification J (𝟙 Osharp.obj))
    (fun _ : Fin (n - 1) ↦ tensorPow n (valPresheaf J G))

end Sheafify

end SheafOfModules

/-! ### Coherence -/

namespace DCAG.SheafOfModules

open CategoryTheory AlgebraicGeometry TopologicalSpace _root_.DCAG.PresheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}
  (F : _root_.SheafOfModules.{u} (structureSheafRing X))

/-- The symmetric powers of positive degree of a coherent sheaf of modules on a ringed space are
coherent. -/
@[stacks 01CK "symmetric powers of a coherent module, in positive degree"]
theorem isCoherent_symmetricPower [_root_.SheafOfModules.IsCoherent F]
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology X.carrier) F) (n : ℕ) (hn : 0 < n) :
    _root_.SheafOfModules.IsCoherent (A.symmetricPower n) := by
  have hT : _root_.SheafOfModules.IsCoherent ((PresheafOfModules.moduleSheafification
      (Opens.grothendieckTopology X.carrier) (𝟙 X.sheaf.obj)).obj
      (PresheafOfModules.tensorPow n
        (_root_.SheafOfModules.valPresheaf (Osharp := X.sheaf)
          (Opens.grothendieckTopology X.carrier) F))) :=
    (coherentModules _).prop_of_iso
      (_root_.SheafOfModules.tensorPieceSheafifyIso (Osharp := X.sheaf)
        (Opens.grothendieckTopology X.carrier) A n)
      (isCoherent_tensorPower F A n hn)
  have hSrc : _root_.SheafOfModules.IsCoherent ((PresheafOfModules.moduleSheafification
      (Opens.grothendieckTopology X.carrier) (𝟙 X.sheaf.obj)).obj
      (PresheafOfModules.relSource
        (_root_.SheafOfModules.valPresheaf (Osharp := X.sheaf)
          (Opens.grothendieckTopology X.carrier) F) n)) :=
    (coherentModules _).prop_of_iso
      (_root_.SheafOfModules.sheafifyRelSourceIso (Osharp := X.sheaf)
        (Opens.grothendieckTopology X.carrier) F n).symm
      (isCoherent_sigma _ fun _ ↦ hT)
  exact (coherentModules _).prop_of_iso
    (_root_.SheafOfModules.symmetricPowerCokernelIso (Osharp := X.sheaf)
      (Opens.grothendieckTopology X.carrier) F A n).symm
    ((coherentModules _).prop_cokernel _ hSrc hT)

end DCAG.SheafOfModules

end
