/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveBundle/SymmetricAlgebraQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SymmetricAlgebraSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SymmetricAlgebraPieceQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.SmallEtaleQuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerCoherent
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian

/-!
# The symmetric algebra of a quasi-coherent module on an algebraic space

Let `W` be an algebraic space and `ℱ` an `𝒪_W`-module on its small étale site, with symmetric
algebra `Sym(ℱ)` (`AlgebraicGeometry.Space.symmetricAlgebra`).

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorPower`: the tensor powers of a quasi-coherent
  module are quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_symmetricAlgebra_piece_natCast` and
  `AlgebraicGeometry.Space.isQuasicoherentOnSite_symmetricAlgebra_piece_of_isQuasicoherentOnSite`:
  every piece of the symmetric algebra of a quasi-coherent module is quasi-coherent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (W : AlgebraicSpaces B S hS) (F : SheafOfModules.{u} (structureRingSheaf B S hS W))

/-- The tensor powers of a quasi-coherent module on an algebraic space are quasi-coherent. -/
theorem isQuasicoherentOnSite_tensorPower (hF : F.IsQuasicoherentOnSite) (n : ℕ) :
    (SheafOfModules.tensorPower (SmallEtale.topology B S hS W.1)
      (Osharp := (smallEtaleRingedSite B S hS W.1 W.2).O) F n).IsQuasicoherentOnSite := by
  obtain _ | n := n
  · exact SheafOfModules.isQuasicoherentOnSite_unit _
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (modulesTensorObjIso B S hS W.1 W.2 F
        (SheafOfModules.tensorPower (SmallEtale.topology B S hS W.1)
          (Osharp := (smallEtaleRingedSite B S hS W.1 W.2).O) F (n + 1)))
      (@isQuasicoherentOnSite_tensorObj B S hS W.1 W.2 F
        (SheafOfModules.tensorPower (SmallEtale.topology B S hS W.1)
          (Osharp := (smallEtaleRingedSite B S hS W.1 W.2).O) F (n + 1)) hF ih)

/-- A finite direct sum of quasi-coherent `𝒪_W`-modules is quasi-coherent, whichever choice of
coproduct is used. -/
theorem isQuasicoherentOnSite_sigma {ι : Type} [Finite ι] (M : ι → Modules.{u, u} B S hS W.1 W.2)
    (h : ∀ i, (M i).IsQuasicoherentOnSite) (inst : HasCoproduct M) :
    (@sigmaObj _ _ _ M inst).IsQuasicoherentOnSite :=
  let : Abelian (Modules.{u, u} B S hS W.1 W.2) :=
    @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS W.1 W.2)
      (smallEtaleRingedSite_wEqualsLocallyBijective B S hS W.1 W.2)
  have : HasZeroObject (Modules.{u, u} B S hS W.1 W.2) := Abelian.hasZeroObject
  have : HasFiniteCoproducts (Modules.{u, u} B S hS W.1 W.2) :=
    Limits.hasFiniteCoproducts_of_hasFiniteBiproducts _
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((coproductIsCoproduct M).coconePointUniqueUpToIso (@coproductIsCoproduct _ _ _ M inst))
    (ObjectProperty.prop_coproduct (SheafOfModules.isQuasicoherentOnSite _) h)

/-- **Every piece of the symmetric algebra of a quasi-coherent module on an algebraic space is
quasi-coherent**, in non-negative degrees: the piece of degree `n` is the cokernel of the sheafified
slot-wise relator map `⊕_{p < n - 1} Tⁿ(ℱ) ⟶ Tⁿ(ℱ)` (`SheafOfModules.symmetricPowerCokernelIso`). -/
theorem isQuasicoherentOnSite_symmetricAlgebra_piece_natCast (hF : F.IsQuasicoherentOnSite)
    (k : ℕ) : ((symmetricAlgebra B S hS W F).piece (k : ℤ)).IsQuasicoherentOnSite := by
  let J := SmallEtale.topology B S hS W.1
  let A := SheafOfModules.sheafifiedAlgebras J
    (Osharp := (smallEtaleRingedSite B S hS W.1 W.2).O) F
  have hT := SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((A.tensorPieceIso k).symm ≪≫ SheafOfModules.tensorPieceSheafifyIso J A k)
    (isQuasicoherentOnSite_tensorPower B S hS W F hF k)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((SheafOfModules.symmetricPowerCokernelIso J F A k).symm ≪≫
      ((isSymmetricAlgebra_symmetricAlgebra B S hS W F).pieceIso
        A.symmetric_isSymmetricAlgebra k).symm)
    (@isQuasicoherentOnSite_cokernel B S hS W.1 W.2 _ _
      (SheafOfModules.IsQuasicoherentOnSite.of_iso (SheafOfModules.sheafifyRelSourceIso J F k).symm
        (isQuasicoherentOnSite_sigma B S hS W _ (fun _ ↦ hT) _)) hT _)

/-- **Every piece of the symmetric algebra of a quasi-coherent module on an algebraic space is
quasi-coherent**, in every integer degree; the negative pieces vanish. -/
theorem isQuasicoherentOnSite_symmetricAlgebra_piece_of_isQuasicoherentOnSite
    (hF : F.IsQuasicoherentOnSite) (n : ℤ) :
    ((symmetricAlgebra B S hS W F).piece n).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_symmetricAlgebra_piece B S hS W F
    (isQuasicoherentOnSite_symmetricAlgebra_piece_natCast B S hS W F hF) n

end AlgebraicGeometry.Space
