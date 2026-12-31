/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricFree/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.SymmetricFree.DegreeZero
public import Preliminaries.SheavesOfModules.SymmetricFree.Sheaf
public import Preliminaries.SheavesOfModules.SymmetricSituation.PowerExact
public import Preliminaries.SheavesOfModules.SymmetricSituation.Quasicoherence
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.Basic

/-!
# Presentations of symmetric powers

Let `G₂ ⟶ G₁ ⟶ G ⟶ 0` be a presentation of a sheaf of modules by free modules.  Then
`G₂ ⊗ Symᵏ(G₁) ⟶ Symᵏ⁺¹(G₁) ⟶ Symᵏ⁺¹(G) ⟶ 0` is exact, and its first two terms are free.  So the
symmetric powers of a quasi-coherent module on a scheme are quasi-coherent.

## Main definitions

* `DCAG.SymmetricFree.tensorSheafFreeIso`: the tensor product of two free modules is free.
* `SheafOfModules.symmetricPiecePresentation`: a presentation of `Symⁿ(G)` from one of `G`.
* `DCAG.RelativeProj.symmetricSituationOfQuasicoherent`: the symmetric algebra of a quasi-coherent
  module, as a graded algebra that has a relative `Proj`.

## Main results

* `DCAG.SliceAlgebra.isQuasicoherent_sheafifiedSymmetricPiece`: the symmetric powers of a
  quasi-coherent module are quasi-coherent.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w

namespace DCAG.SymmetricFree

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [UnivLE.{max v u, w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The tensor product of the free modules on `I` and `K` is the free module on `I × K`. -/
noncomputable def tensorSheafFreeIso (I K : Type w) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).obj
        (SheafOfModules.free I)).obj
      (SheafOfModules.free K) ≅
      SheafOfModules.free (R := toRingCat J Osharp) (I × K) :=
  DCAG.SheafOfModules.TensorProduct.freeTensorIso Osharp I K

end DCAG.SymmetricFree

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [UnivLE.{max v u, w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  (G : SheafOfModules.{w} (toRingCat J Osharp))

omit [UnivLE.{max v u, w}] in
/-- The relations and the generators of a presentation form an exact sequence. -/
theorem Presentation.exact_relations_generators (P : G.Presentation) :
    (ShortComplex.mk (P.relations.π ≫ kernel.ι P.generators.π) P.generators.π
      (by rw [Category.assoc, kernel.condition, comp_zero])).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  convert P.isColimit using 1

omit [UnivLE.{max v u, w}] in
/-- An exact sequence with an epimorphism at the end stays so if its first two terms are replaced by
isomorphic ones. -/
theorem _root_.CategoryTheory.ShortComplex.exact_and_epi_of_iso {D : Type*} [Category D]
    [Abelian D] {S : ShortComplex D} (hS : S.Exact ∧ Epi S.g) {X₁ X₂ : D}
    (e₁ : S.X₁ ≅ X₁) (e₂ : S.X₂ ≅ X₂)
    (hfg : (e₁.inv ≫ S.f ≫ e₂.hom) ≫ e₂.inv ≫ S.g = 0) :
    (ShortComplex.mk (e₁.inv ≫ S.f ≫ e₂.hom) (e₂.inv ≫ S.g) hfg).Exact ∧ Epi (e₂.inv ≫ S.g) := by
  have := hS.2
  exact ⟨ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ (Iso.refl _) (by simp) (by simp)) hS.1,
    epi_comp _ _⟩

/-- A presentation of `Sym¹⁺ᵏ(G)` from a presentation of `G`.  Its generators are the monomials of
degree `k + 1` in the generators of `G`, and its relations are the products of a relation of `G`
with a monomial of degree `k`. -/
noncomputable def symmetricPiecePresentationSucc (P : G.Presentation) (k : ℕ) :
    ((sheafifiedSymmetricAlgebra J G).piece (1 + (k : ℤ))).Presentation := by
  letI : Epi P.generators.π := P.generators.epi
  set M₁ : SheafOfModules.{w} (toRingCat J Osharp) := free P.generators.I with hM₁
  set p : M₁ ⟶ G := P.generators.π with hp
  set q : free P.relations.I ⟶ M₁ := P.relations.π ≫ kernel.ι p with hq
  have hqp : q ≫ p = 0 := by rw [hq, Category.assoc, kernel.condition, comp_zero]
  have hS := exact_and_epi_symmetricPresentationShortComplex q p hqp
    (Presentation.exact_relations_generators J G P) (k : ℤ) (1 + (k : ℤ)) (by positivity) rfl
  set S := GradedAlgebra.symmetricPresentationShortComplex
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁)
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J G).isUniversal.1 q p hqp (k : ℤ)
      (1 + (k : ℤ)) rfl with hSdef
  have hdeg : (1 + (k : ℤ)) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  set e₂ : S.X₂ ≅ free (R := toRingCat J Osharp)
        {d : P.generators.I →₀ ℕ | Finsupp.degree d = k + 1} :=
    eqToIso (congrArg (sheafifiedSymmetricAlgebra J M₁).piece hdeg) ≪≫
      DCAG.SymmetricFree.sheafifiedSymmetricPieceFreeIso J P.generators.I (k + 1) with he₂
  set e₁ : S.X₁ ≅ free (R := toRingCat J Osharp)
        (P.relations.I × {d : P.generators.I →₀ ℕ | Finsupp.degree d = k}) :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).obj
        (free P.relations.I)).mapIso
      (DCAG.SymmetricFree.sheafifiedSymmetricPieceFreeIso J P.generators.I k) ≪≫
      DCAG.SymmetricFree.tensorSheafFreeIso J _ _ with he₁
  set f := e₁.inv ≫ S.f ≫ e₂.hom with hf
  set g := e₂.inv ≫ S.g with hg
  have hfg : f ≫ g = 0 := by
    rw [hf, hg, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, S.zero, comp_zero]
  exact presentationOfIsCokernelFree f g hfg
    ((ShortComplex.mk f g hfg).exact_and_epi_g_iff_g_is_cokernel.1
      (ShortComplex.exact_and_epi_of_iso hS e₁ e₂ hfg)).some

/-- A presentation of `Symⁿ(G)` from a presentation of `G`. -/
noncomputable def symmetricPiecePresentation (P : G.Presentation) (n : ℕ) :
    ((sheafifiedSymmetricAlgebra J G).piece (n : ℤ)).Presentation := by
  obtain _ | k := n
  · exact sheafifiedSymmetricPieceZeroPresentation J G
  · exact Presentation.ofIsIso
      (eqToHom (congrArg (sheafifiedSymmetricAlgebra J G).piece
        (by push_cast; ring : (1 + (k : ℤ)) = ((k + 1 : ℕ) : ℤ))))
      (symmetricPiecePresentationSucc J G P k)

end SheafOfModules

namespace DCAG

open _root_.AlgebraicGeometry TopologicalSpace _root_.SheafOfModules

/-- The symmetric powers of a quasi-coherent module on a scheme are quasi-coherent. -/
@[stacks 01CK "symmetric powers of a quasi-coherent module"]
theorem SliceAlgebra.isQuasicoherent_sheafifiedSymmetricPiece (X : Scheme.{u})
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    ((sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) F).piece
      (n : ℤ)).IsQuasicoherent :=
  SliceAlgebra.isQuasicoherent_piece_of_symmetricPowerPresentations X F (n : ℤ)
    fun _ _ P ↦ symmetricPiecePresentation _ _ P n

/-- The relative `Proj` situation of the symmetric algebra of a quasi-coherent module `F` on a
scheme. -/
noncomputable def RelativeProj.symmetricSituationOfQuasicoherent (X : Scheme.{u})
    (F : X.Modules) [F.IsQuasicoherent] : RelativeProj.Situation.{u} :=
  RelativeProj.symmetricSituation X F
    fun n ↦ SliceAlgebra.isQuasicoherent_sheafifiedSymmetricPiece X F n

end DCAG
