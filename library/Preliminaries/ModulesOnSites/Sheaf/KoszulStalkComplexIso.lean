/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulStalkComplexIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.KoszulSheafDifferential
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkIntegerSupport
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.Tags.StacksAttribute

/-!
# The stalk of the Koszul complex of a sequence of global sections

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}

/-- The stalk functor preserves zero morphisms. -/
instance stalkFunctor_preservesZeroMorphisms
    (O : Sheaf (Opens.grothendieckTopology ↥X) RingCat.{u}) (x : ↥X) :
    (stalkFunctor O x).PreservesZeroMorphisms :=
  have := stalkFunctor_preservesColimits O x
  inferInstance

/-- The stalk functor preserves zero morphisms, for a sheaf of commutative rings. -/
instance stalkFunctor_toRingCat_preservesZeroMorphisms
    (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) (x : ↥X) :
    (stalkFunctor (toRingCat (Opens.grothendieckTopology ↥X) Osharp) x).PreservesZeroMorphisms :=
  stalkFunctor_preservesZeroMorphisms _ x

end AlgebraicGeometry.SheafOfModules

namespace DCAG.RegularSequence

open DCAG.SheafOfModules

section StalkComplex

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}

/-- The stalk functor with values in abelian groups. -/
noncomputable abbrev stalkAbFunctor
    (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) (x : ↥X) :
    SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp) ⥤ AddCommGrpCat.{u} :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor
      (toRingCat (Opens.grothendieckTopology ↥X) Osharp) x ⋙
    forget₂ (ModuleCat.{u} ↑(TopCat.Presheaf.stalk (C := RingCat.{u})
      (toRingCat (Opens.grothendieckTopology ↥X) Osharp).obj x)) AddCommGrpCat.{u}

/-- The functor from modules over the stalk ring to abelian groups. -/
noncomputable abbrev koszulAbFunctor
    (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}) (x : ↥X) :
    ModuleCat.{u} ↑(TopCat.Presheaf.stalk Osharp.obj x) ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} ↑(TopCat.Presheaf.stalk Osharp.obj x)) AddCommGrpCat.{u}

variable (A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
  (koszulFreeSheaf Osharp r))

/-- The stalk of `⋀^n O^r` is the term in degree `n` of the Koszul complex over the stalk ring. -/
noncomputable def exteriorKoszulStalkAbIso (x : ↥X)
    (g : Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)) (n : ℕ) :
    (stalkAbFunctor Osharp x).obj (A.exteriorPower n) ≅
      (koszulAbFunctor Osharp x).obj ((Koszul.seqComplex g).X n) :=
  (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A n x).toAddEquiv.toAddCommGrpIso

end StalkComplex

section Free

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}

variable {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Osharp r)}

variable {φ : koszulFreeSheaf Osharp r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

namespace KoszulChainData

variable (K : KoszulChainData.{u, u, u} A φ)

/-- The differential of the chain complex in nonnegative degrees is `dNat`. -/
theorem chain_d_eq_dNat (n : ℕ) :
    K.chain.d ((n + 1 : ℕ) : ℤ) ((n : ℕ) : ℤ) =
      eqToHom (K.chain_X ((n + 1 : ℕ) : ℤ)) ≫ K.dNat n ≫
        eqToHom (K.chain_X ((n : ℕ) : ℤ)).symm := by
  rw [← K.chain_d_natCast n]
  simp

/-- The stalk of the differential of the chain complex is that of `dNat`. -/
theorem stalkAbFunctor_map_chain_d (x : ↥X) (n : ℕ) :
    (stalkAbFunctor Osharp x).map (K.chain.d ((n + 1 : ℕ) : ℤ) ((n : ℕ) : ℤ)) =
      ((stalkAbFunctor Osharp x).mapIso (eqToIso (K.chain_X ((n + 1 : ℕ) : ℤ)))).hom ≫
        (stalkAbFunctor Osharp x).map (K.dNat n) ≫
          ((stalkAbFunctor Osharp x).mapIso (eqToIso (K.chain_X ((n : ℕ) : ℤ)))).inv := by
  rw [chain_d_eq_dNat]
  exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))

/-- The stalk of the chain complex in degree `n` is the term of the Koszul complex over the stalk
ring. -/
noncomputable def stalkChainXIso (x : ↥X)
    (g : Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)) (n : ℕ) :
    (stalkAbFunctor Osharp x).obj (K.chain.X ((n : ℕ) : ℤ)) ≅
      (koszulAbFunctor Osharp x).obj ((Koszul.seqComplex g).X n) :=
  (stalkAbFunctor Osharp x).mapIso (eqToIso (K.chain_X ((n : ℕ) : ℤ))) ≪≫
    exteriorKoszulStalkAbIso A x g n

variable (f : Fin r → ↑(Osharp.obj.obj (op (⊤ : Opens ↥X))))
  (hφ : ∀ k : Fin r,
    ((SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv φ
      (ULift.up k)).val (op (⊤ : Opens ↥X)) = f k)

include hφ in
/-- `exteriorKoszulStalkAbIso` respects the differentials. -/
theorem exteriorKoszulStalkAbIso_comm (x : ↥X) (n : ℕ) :
    (exteriorKoszulStalkAbIso A x
            (fun k ↦ TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x)
              (f k)) (n + 1)).hom ≫
        (koszulAbFunctor Osharp x).map ((Koszul.seqComplex fun k ↦
          TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x)
            (f k)).d (n + 1) n) =
      (stalkAbFunctor Osharp x).map (K.dNat n) ≫
        (exteriorKoszulStalkAbIso A x
          (fun k ↦ TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x)
            (f k)) n).hom := by
  ext m
  rw [Koszul.seqComplex_d]
  exact (exteriorKoszulStalkEquiv_stalkLin K f hφ n x m).symm

include hφ in
/-- `stalkChainXIso` respects the differentials. -/
theorem stalkChainXIso_comm (x : ↥X) (n : ℕ) :
    (K.stalkChainXIso x (fun k ↦ TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x
            (Opens.mem_top x) (f k)) (n + 1)).hom ≫
        (koszulAbFunctor Osharp x).map ((Koszul.seqComplex fun k ↦
          TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x)
            (f k)).d (n + 1) n) =
      (((stalkAbFunctor Osharp x).mapHomologicalComplex (ComplexShape.down ℤ)).obj K.chain).d
          ((n + 1 : ℕ) : ℤ) ((n : ℕ) : ℤ) ≫
        (K.stalkChainXIso x (fun k ↦ TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x
          (Opens.mem_top x) (f k)) n).hom := by
  simp only [stalkChainXIso, Iso.trans_hom, Functor.mapHomologicalComplex_obj_d,
    stalkAbFunctor_map_chain_d, Category.assoc, Iso.inv_hom_id_assoc]
  rw [exteriorKoszulStalkAbIso_comm K f hφ x n]

/-- The stalk of the chain complex is zero in negative degrees. -/
theorem isZero_stalkChain_X_of_neg (x : ↥X) (n : ℤ) (hn : n < 0) :
    IsZero ((((stalkAbFunctor Osharp x).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj K.chain).X n) :=
  Functor.map_isZero (stalkAbFunctor Osharp x) (K.isZero_chain_X_of_neg hn)

include hφ in
/-- The stalk of the Koszul complex of a sequence of global sections is the Koszul complex of the
germs. -/
noncomputable def stalkChainIso (x : ↥X) :
    (((stalkAbFunctor Osharp x).mapHomologicalComplex (ComplexShape.down ℤ)).obj K.chain) ≅
      (DCAG.ChainComplexIntBridge.natToIntAbFunctor
          ↑(TopCat.Presheaf.stalk Osharp.obj x)).obj
        (Koszul.seqComplex fun k ↦
          TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)) :=
  DCAG.ChainComplexIntBridge.isoNatToIntAb _ _
    (K.stalkChainXIso x fun k ↦
      TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k))
    (K.stalkChainXIso_comm f hφ x) (K.isZero_stalkChain_X_of_neg x)

end KoszulChainData

end Free

end DCAG.RegularSequence
