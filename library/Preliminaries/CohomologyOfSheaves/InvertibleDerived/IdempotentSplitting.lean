/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedIdempotentSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Idempotents
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IdempotentSplitting
import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct

/-!
# Splitting an object of the derived category along global idempotents

Let $(X, \mathcal O_X)$ be a ringed space, $K$ a complex of $\mathcal O_X$-modules and $(e_n)$ a
locally finite family of orthogonal idempotents of $\Gamma(X, \mathcal O_X)$ with sum $1$ such that
$e_n$ acts on $H^k(K)$ as $1$ for $k = n$ and as $0$ otherwise.  If each $H^n(K)$ is invertible over
$e_n \mathcal O_X$, then $K$ satisfies condition (2) of Stacks 0FPG.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.smulHom`: multiplication by a global section of $\mathcal O_X$.

## Main results

* `DCAG.Cohomology.InvertibleDerived.hasInvertibleModuleDecomposition_of_idempotents`: condition (2)
  from such a family.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-! ### Multiplication by a global section -/

section SMul

variable (s : X.presheaf.obj (op ⊤))

/-- $s (r m) = r (s m)$ for a global section $s$ and a section $r$ over $U$. -/
theorem smul_smul_comm (U : (Opens X.carrier)ᵒᵖ) {F : Mod X.sheaf}
    (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U) (m : F.val.obj U) :
    ringSec (U := U) (globalRes s U.unop) • (r • m) =
      r • ringSec (U := U) (globalRes s U.unop) • m :=
  (mul_smul (ringSec (U := U) (globalRes s U.unop)) r m).symm.trans
    ((congrArg (fun a : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U ↦ a • m)
      (mul_comm (G := ↑(X.presheaf.obj U)) (globalRes s U.unop) r)).trans
      (mul_smul r (ringSec (U := U) (globalRes s U.unop)) m))

/-- Multiplication by a global section of $\mathcal O_X$ on an $\mathcal O_X$-module. -/
def smulHom (F : Mod X.sheaf) : F ⟶ F :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
        { toFun := fun m ↦ ringSec (U := U) (globalRes s U.unop) • m
          map_add' := fun m m' ↦ smul_add _ m m'
          map_smul' := fun r m ↦ smul_smul_comm s U r m }
     naturality := fun {U V} f ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
        ((F.val.map_smul f (ringSec (U := U) (globalRes s U.unop)) m).trans
          (congrArg (fun a : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj V ↦
            a • F.val.map f m) (map_globalRes s f))).symm) }⟩

/-- Multiplication by a global section commutes with every morphism of $\mathcal O_X$-modules. -/
@[reassoc]
theorem smulHom_naturality {F G : Mod X.sheaf} (φ : F ⟶ G) :
    φ ≫ smulHom s G = smulHom s F ≫ φ := by
  ext U m
  exact ((φ.val.app U).hom.map_smul _ m).symm

/-- Multiplication by $s$ and then by $t$ is multiplication by $ts$. -/
theorem smulHom_comp (t : X.presheaf.obj (op ⊤)) (F : Mod X.sheaf) :
    smulHom s F ≫ smulHom t F = smulHom (t * s) F := by
  ext U m
  exact ((mul_smul (ringSec (U := U) (globalRes t U.unop)) (ringSec (U := U) (globalRes s U.unop))
    m).symm.trans
    (congrArg (fun a : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U ↦ a • m)
      (globalRes_mul t s U.unop).symm))

/-- Multiplication by a global section, as an endomorphism of the identity functor of the category
of $\mathcal O_X$-modules. -/
def smulNatTrans : 𝟭 (Mod X.sheaf) ⟶ 𝟭 (Mod X.sheaf) where
  app F := smulHom s F
  naturality _ _ φ := smulHom_naturality s φ

/-- The component of `smulNatTrans s` at $F$ is `smulHom s F`. -/
theorem smulNatTrans_app (F : Mod X.sheaf) : (smulNatTrans s).app F = smulHom s F := rfl

/-- Multiplication by $s$ and then by $t$ is multiplication by $ts$, on the identity functor. -/
theorem smulNatTrans_comp (t : X.presheaf.obj (op ⊤)) :
    smulNatTrans s ≫ smulNatTrans t = smulNatTrans (t * s) :=
  NatTrans.ext (funext fun F ↦ smulHom_comp s t F)

end SMul

/-! ### The decomposition given by global idempotents -/

section Decomposition

variable (L : LocallyFiniteIdempotents X) {K : CochainComplex (Mod X.sheaf) ℤ}

/-- Multiplication by $e_n$ is idempotent. -/
theorem smulNatTrans_idem (n : ℤ) :
    smulNatTrans (L.e n) ≫ smulNatTrans (L.e n) = smulNatTrans (L.e n) := by
  rw [smulNatTrans_comp, (L.idem n).eq]

variable {L} (hK : ActsOnHomology (fun n ↦ smulNatTrans (L.e n)) K)

include hK in
/-- $e_n$ acts as the identity on $H^n(K)$. -/
theorem actsAsOne_homology (n : ℤ) : L.ActsAsOne n (K.homology n) := by
  intro U m
  have h := hK n n
  rw [ite_eq_left rfl, smulNatTrans_app] at h
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.val.app U) h) m

/-- Let $(e_n)$ be a locally finite family of orthogonal idempotents with sum $1$ such that $e_n$
acts on $H^k(K)$ as $1$ for $k = n$ and as $0$ otherwise. If each $H^n(K)$ is invertible over
$e_n \mathcal O_X$, then $K$ satisfies condition (2) of Stacks 0FPG. -/
theorem hasInvertibleModuleDecomposition_of_idempotents
    [HasDerivedCategory.{d} (Mod X.sheaf)]
    (hinv : ∀ n, DCAG.SheafOfModules.Tensor.IsInvertibleModule (L.factor n)
      (LocallyFiniteIdempotents.factorModule (actsAsOne_homology hK n))) :
    HasInvertibleModuleDecomposition X (DerivedCategory.Q.obj K) := by
  let _i1 : HasCoproducts.{u} (DerivedModules X.sheaf) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  let _i2 : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (DerivedCategory.Q (C := Mod X.sheaf)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts _ _
  let _i3 : PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := Mod X.sheaf)) :=
    preservesColimitsOfShape_discrete_shrink.{u} _ _
  let _i4 : HasExactColimitsOfShape (Discrete (ULift.{u} ℤ)) (Mod X.sheaf) := inferInstance
  let _i5 : HasExactColimitsOfShape (Discrete ℤ) (Mod X.sheaf) :=
    HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence Equiv.ulift)
  obtain ⟨e⟩ := nonempty_Q_obj_iso_sigma_single (smulNatTrans_idem L) hK
  exact ⟨L.productDecomposition, fun n ↦ LocallyFiniteIdempotents.factorModule
      (actsAsOne_homology hK n), hinv,
    ⟨e ≪≫ Sigma.mapIso fun n ↦ (DerivedCategory.singleFunctor _ n).mapIso
      (LocallyFiniteIdempotents.toOXModFactorModuleIso (actsAsOne_homology hK n)).symm⟩⟩

end Decomposition

end DCAG.Cohomology.InvertibleDerived

end
