/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.RestrictScalars
import FourierMukai.ForStacks.Homology.HomComplex.Single
import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineExtTildeIso
import StacksFrontier.Homology.ExtendScalars.AlongARingIsomorphism
import StacksFrontier.Homology.HomComplex.RHom.BaseChange.Invertibility
import StacksFrontier.Homology.HomComplex.RHom.ScalarTransportReconciliation
import StacksFrontier.Homology.Tor.FlatDerivedExtensionScalars

/-!
# Flat base change of derived Hom and of Ext

For a flat ring map $A \to B$, a pseudo-coherent $K \in D(A)$ and a bounded below $M \in D(A)$,
the base change map $R\operatorname{Hom}_A(K, M) \otimes_A^L B \to
R\operatorname{Hom}_B(K \otimes_A^L B, M \otimes_A^L B)$ is an isomorphism
([Stacks, Tag 0A6A]), and on cohomology it gives
$\operatorname{Ext}^q_A(K, M) \otimes_A B \cong
\operatorname{Ext}^q_B(K \otimes_A^L B, M \otimes_A^L B)$.

## Main definitions

* `Stacks.DerivedHom.BaseChangeIso.derivedHomBaseChangeIso`: the base change map as an
  isomorphism.
* `Stacks.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomIso`: the isomorphism
  $H^q(R\operatorname{Hom}_A(K, M)) \otimes_A B \cong
  H^q(R\operatorname{Hom}_B(K \otimes_A^L B, M \otimes_A^L B))$.
* `Stacks.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomSingleIso`: for a finite module
  $M$ and a module $N$ over a Noetherian ring $A$, $\operatorname{Ext}^q_A(M, N) \otimes_A B \cong
  \operatorname{Ext}^q_B(M \otimes_A B, N \otimes_A B)$.
* `Stacks.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomRestrictScalarsIso`: for an
  isomorphism of rings $A \cong B$ and $B$-modules $M$ and $N$,
  $\operatorname{Ext}^q_A(M, N) \otimes_A B \cong \operatorname{Ext}^q_B(M, N)$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.  The functor $- \otimes_A^L B$ is any total left derived functor of extension of
scalars.  The first isomorphism is stated for the derived Hom
`Stacks.DerivedHom.ScalarTransportedInternalHom.hom` of [Stacks, Tag 0E1X], the second for
`StacksDraft.DerivedHom.derivedHomAdjunction`.

## References

* [Stacks, Tags 0A6A, 0E1X]
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace Stacks.DerivedHom.BaseChangeIso

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
  (L : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  (comparison : DerivedCategory.Q ⋙ L ⟶
    (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
  [L.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
  (K M : DerivedCategory (ModuleCat.{u} A))
  (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
  (hM : (DerivedCategory.TStructure.t).plus M)

/-- For a flat ring map $A \to B$, a pseudo-coherent $K \in D(A)$ and a bounded below
$M \in D(A)$, the base change map $R\operatorname{Hom}_A(K, M) \otimes_A^L B \to
R\operatorname{Hom}_B(K \otimes_A^L B, M \otimes_A^L B)$ of [Stacks, Tag 0E1X], as the
isomorphism it is by [Stacks, Tag 0A6A]
(`Stacks.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange`).  Here $- \otimes_A^L B$ is any
total left derived functor `L` of extension of scalars. -/
def derivedHomBaseChangeIso :
    L.obj ((Stacks.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} A).obj (op K, M)) ≅
      (Stacks.DerivedHom.ScalarTransportedInternalHom.hom.{u, u} B).obj
        (op (L.obj K), L.obj M) :=
  have : (ModuleCat.extendScalars.{u, u, u} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  have : (ModuleCat.restrictScalars.{u} f).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f).isRightAdjoint
  have : (ModuleCat.restrictScalars.{u} f).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj f).isLeftAdjoint
  have := Stacks.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, u, u} f L comparison
    K M (Or.inr (Or.inr (Or.inl ⟨hf, hK, hM⟩)))
  asIso (Stacks.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, u, u} f L comparison K M)

/-- For a flat ring map $A \to B$, a pseudo-coherent $K \in D(A)$ and a bounded below
$M \in D(A)$, the isomorphism of $B$-modules $\operatorname{Ext}^q_A(K, M) \otimes_A B \cong
\operatorname{Ext}^q_B(K \otimes_A^L B, M \otimes_A^L B)$, where $\operatorname{Ext}^q =
H^q(R\operatorname{Hom})$ and $- \otimes_A^L B$ is any total left derived functor `L` of
extension of scalars: as $B$ is flat, `L` is extension of scalars applied degreewise
(`RingTheory.TorIndependence.isLeftDerivedFunctor_mapDerivedCategory`), which commutes with
cohomology, and then `derivedHomBaseChangeIso` ([Stacks, Tag 0A6A]) applies.  The two spellings
of $R\operatorname{Hom}$ in AxiomMath are compared by
`StacksDraft.DerivedHom.derivedHomAdjunctionHomObjCompare` and
`Stacks.DerivedHom.ScalarTransportedInternalHom.hom_obj`. -/
def extendScalarsHomologyDerivedHomIso (q : ℤ) :
    (ModuleCat.extendScalars.{u, u, u} f).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).obj
          ((StacksDraft.DerivedHom.derivedHomAdjunction (R := A)).hom.obj (op K, M))) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) q).obj
        ((StacksDraft.DerivedHom.derivedHomAdjunction (R := B)).hom.obj
          (op (L.obj K), L.obj M)) :=
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := RingTheory.TorIndependence.isLeftDerivedFunctor_mapDerivedCategory
    (ModuleCat.extendScalars.{u, u, u} f)
  (ModuleCat.extendScalars.{u, u, u} f).mapIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).mapIso
        (StacksDraft.DerivedHom.derivedHomAdjunctionHomObjCompare A K M ≪≫
          eqToIso (Stacks.DerivedHom.ScalarTransportedInternalHom.hom_obj A K M).symm)) ≪≫
    ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (ModuleCat.extendScalars.{u, u, u} f) q).app _).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) q).mapIso
      (((Functor.leftDerivedNatIso L (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory
          comparison (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom
          (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
          (Iso.refl _)).app _).symm ≪≫
        derivedHomBaseChangeIso f hf L comparison K M hK hM ≪≫
        eqToIso (Stacks.DerivedHom.ScalarTransportedInternalHom.hom_obj B _ _) ≪≫
        (StacksDraft.DerivedHom.derivedHomAdjunctionHomObjCompare B _ _).symm)

/-- For a flat ring map $A \to B$ from a Noetherian ring, a finite $A$-module $M$ and an
$A$-module $N$, the isomorphism of $B$-modules $\operatorname{Ext}^q_A(M, N) \otimes_A B \cong
\operatorname{Ext}^q_B(M \otimes_A B, N \otimes_A B)$ of [Stacks, Tag 0A6A]
(`extendScalarsHomologyDerivedHomIso`), where $\operatorname{Ext}^q$ is $H^q$ of the derived
Hom of the modules placed in degree zero: as $B$ is flat, $- \otimes_A^L B$ of a module in degree
zero is its extension of scalars in degree zero. -/
def extendScalarsHomologyDerivedHomSingleIso [IsNoetherianRing A] (M N : ModuleCat.{u} A)
    [Module.Finite A M] (q : ℤ) :
    (ModuleCat.extendScalars.{u, u, u} f).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).obj
          ((StacksDraft.DerivedHom.derivedHomAdjunction (R := A)).hom.obj
            (op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M),
              (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N))) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) q).obj
        ((StacksDraft.DerivedHom.derivedHomAdjunction (R := B)).hom.obj
          (op ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
              ((ModuleCat.extendScalars.{u, u, u} f).obj M)),
            (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
              ((ModuleCat.extendScalars.{u, u, u} f).obj N))) :=
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := RingTheory.TorIndependence.isLeftDerivedFunctor_mapDerivedCategory
    (ModuleCat.extendScalars.{u, u, u} f)
  extendScalarsHomologyDerivedHomIso f hf (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory
      (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom _ _
      (Dualizing.isPseudoCoherent_singleFunctor_obj M)
      ⟨0, inferInstance⟩ q ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) q).mapIso
      ((StacksDraft.DerivedHom.derivedHomAdjunction (R := B)).hom.mapIso
        (Iso.prod
          (((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategorySingleFunctor 0).app M).symm.op
          (((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategorySingleFunctor 0).app N)))

/-- For an isomorphism of rings $e \colon A \cong B$ with $B$ Noetherian, a finite $B$-module $M$
and a $B$-module $N$, the isomorphism of $B$-modules $\operatorname{Ext}^q_A(M, N) \otimes_A B
\cong \operatorname{Ext}^q_B(M, N)$, where $A$ acts on $M$ and $N$ through $e$: it is
`extendScalarsHomologyDerivedHomSingleIso` and $M \otimes_A B \cong M$. -/
def extendScalarsHomologyDerivedHomRestrictScalarsIso {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (e : A ≃+* B) (M N : ModuleCat.{u} B) [Module.Finite B M] (q : ℤ) :
    (ModuleCat.extendScalars.{u, u, u} e.toRingHom).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).obj
          ((StacksDraft.DerivedHom.derivedHomAdjunction (R := A)).hom.obj
            (op ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
                ((ModuleCat.restrictScalars e.toRingHom).obj M)),
              (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
                ((ModuleCat.restrictScalars e.toRingHom).obj N)))) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) q).obj
        ((StacksDraft.DerivedHom.derivedHomAdjunction (R := B)).hom.obj
          (op ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M),
            (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj N)) :=
  have := isNoetherianRing_of_ringEquiv B e.symm
  have := ModuleCat.finite_restrictScalars_of_ringEquiv e M
  let ε (P : ModuleCat.{u} B) := (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).mapIso
    ((ModuleCat.restrictExtendScalarsSelfIso e).app P)
  extendScalarsHomologyDerivedHomSingleIso e.toRingHom (RingHom.Flat.of_bijective e.bijective)
      _ _ q ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((StacksDraft.DerivedHom.derivedHomAdjunction (R := B)).hom.mapIso
        (Iso.prod (ε M).symm.op (ε N)))

end Stacks.DerivedHom.BaseChangeIso
