/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedAcyclicPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import Mathlib.Tactic.Basify
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel

/-!
# The derived direct image of a complex with acyclic terms on an algebraic space

Let $f \colon X \to Y$ be a morphism of algebraic spaces such that $Rf_*$ raises the degrees of
objects of $D_{QCoh}(X)$ by a bounded amount, and $K$ a complex of quasi-coherent modules on $X$
whose terms are acyclic for $f_*$. Then $f_*K \cong Rf_*K$ in $D(Y)$.

## Main results

* `AlgebraicGeometry.Space.isIso_to_rightDerived_of_termwise_acyclic`: this isomorphism.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_homology`: the cohomology of a complex of
  quasi-coherent modules is quasi-coherent.

## References

* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

/-! ### Closure of an object property along truncations and cohomology -/

/-- If the terms of a complex have a property closed under kernels and cokernels, so has its
cohomology. -/
private lemma prop_homology_of_prop_X {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A)
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] (K : CochainComplex A ℤ)
    (hK : ∀ n : ℤ, P (K.X n)) (i : ℤ) :
    P (K.homology i) :=
  P.prop_of_isColimit_cokernelCofork
    (K.homologyIsCokernel ((ComplexShape.up ℤ).prev i) i rfl) (hK _)
    (P.prop_of_isLimit_kernelFork
      (K.cyclesIsKernel i ((ComplexShape.up ℤ).next i) rfl) (hK i) (hK _))

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules

/-! ### Quasi-coherence of truncations and of cohomology -/

/-- The terms of a stupid truncation of a complex of quasi-coherent modules are quasi-coherent. -/
private lemma isQuasicoherentOnSite_stupidTrunc_X {ι : Type*} {c : ComplexShape ι}
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) (e : c.Embedding (ComplexShape.up ℤ))
    [e.IsRelIff] (i : ℤ) : ((K.stupidTrunc e).X i).IsQuasicoherentOnSite := by
  by_cases hi : ∃ j, e.f j = i
  · obtain ⟨j, hj⟩ := hi
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso (K.stupidTruncXIso e hj).symm (hqc i)
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (K.isZero_stupidTrunc_X e i (by simpa using hi))

/-- The terms of the stupid truncation in degrees $\le a$ of a complex of quasi-coherent modules are
quasi-coherent. -/
theorem isQuasicoherentOnSite_stupidTruncLE_X
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) (a i : ℤ) :
    ((K.stupidTrunc (ComplexShape.embeddingUpIntLE a)).X i).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_stupidTrunc_X B S hS K hqc _ i

/-- The cohomology of a complex of quasi-coherent modules on an algebraic space is quasi-coherent.
-/
theorem isQuasicoherentOnSite_homology
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) (i : ℤ) :
    (K.homology i).IsQuasicoherentOnSite :=
  prop_homology_of_prop_X (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) K hqc i

/-- A complex of quasi-coherent modules has quasi-coherent cohomology in the derived category. -/
theorem isQuasicoherentOnSite_derived_homology
    [HasDerivedCategory (Modules.{u, u} B S hS X.1 X.2)]
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) :
    ∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
      (DerivedCategory.Q.obj K)).IsQuasicoherentOnSite := fun i ↦
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors (Modules.{u, u} B S hS X.1 X.2) i).app K).symm
    (isQuasicoherentOnSite_homology B S hS K hqc i)

/-! ### The derived functor on a stupid truncation -/

/-- Let $Rf$ send objects of $D_{QCoh}(X)$ in degrees $\le d$ to degrees $\le d + N - 1$, and let
$K$ be a complex of quasi-coherent modules. For $q \ge a + N$ the map $H^q(Rf(\sigma^{\ge a}K)) \to
H^q(Rf(K))$ is an isomorphism. -/
theorem isIso_homologyFunctor_map_rightDerived_stupidTrunc
    [HasDerivedCategory (Modules.{u, u} B S hS X.1 X.2)]
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤ DerivedCategory T)
    [Rf.CommShift ℤ] [Rf.IsTriangulated] (N : ℤ)
    (hUpper : ∀ (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        E).IsQuasicoherentOnSite) →
      E.IsLE d → (Rf.obj E).IsLE (d + N - 1))
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) (a q : ℤ) (ha : a + N ≤ q) :
    IsIso ((DerivedCategory.homologyFunctor T q).map
      (Rf.map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
          (ComplexShape.up ℤ)).map
          (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)))))) := by
  let tail := K.stupidTrunc (ComplexShape.embeddingUpIntLE (a - 1))
  have hTail : (Rf.obj (DerivedCategory.Q.obj tail)).IsLE (a - 1 + N - 1) :=
    hUpper (DerivedCategory.Q.obj tail) (a - 1)
      (isQuasicoherentOnSite_derived_homology B S hS tail
        (isQuasicoherentOnSite_stupidTruncLE_X B S hS K hqc (a - 1)))
      (DCAG.DerivedAcyclic.isLE_stupidTruncLE K (a - 1))
  let Tri := (DerivedCategory.Qh ⋙ Rf).mapTriangle.obj
    (CategoryTheory.Functor.stupidTruncTriangleh K (a - 1))
  have hTri : Tri ∈ distTriang (DerivedCategory T) :=
    (DerivedCategory.Qh ⋙ Rf).map_distinguished _
      (CategoryTheory.Functor.stupidTruncTriangleh_distinguished K (a - 1))
  have hTail' : Tri.obj₃.IsLE (a - 1 + N - 1) :=
    DerivedCategory.TStructure.t.isLE_of_iso
      (Rf.mapIso ((DerivedCategory.quotientCompQhIso
        (Modules.{u, u} B S hS X.1 X.2)).symm.app tail)) (a - 1 + N - 1)
  have hepi : Epi ((DerivedCategory.homologyFunctor T q).map Tri.mor₁) :=
    ((DerivedCategory.homologyFunctor T 0).homologySequence_epi_shift_map_mor₁_iff
      Tri hTri q).2 ((Tri.obj₃.isZero_of_isLE (a - 1 + N - 1) q (by lia)).eq_of_tgt _ _)
  have hmono : Mono ((DerivedCategory.homologyFunctor T q).map Tri.mor₁) :=
    ((DerivedCategory.homologyFunctor T 0).homologySequence_mono_shift_map_mor₁_iff
      Tri hTri (q - 1) q (by lia)).2
      ((Tri.obj₃.isZero_of_isLE (a - 1 + N - 1) (q - 1) (by lia)).eq_of_src _ _)
  have hiso : IsIso ((DerivedCategory.homologyFunctor T q).map Tri.mor₁) :=
    isIso_of_mono_of_epi _
  change IsIso ((DerivedCategory.homologyFunctor T q).map
    ((DerivedCategory.Qh ⋙ Rf).map
      ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)).map
        (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (a - 1 + 1)))))) at hiso
  rw [show a - 1 + 1 = a by lia] at hiso
  simpa only [Functor.comp_map] using hiso

/-! ### The comparison at a complex with right-acyclic terms -/

/-- The comparison of $f_*K$ and $Rf_*K$ is an isomorphism on $H^q$, for a complex $K$ of
quasi-coherent modules which are acyclic for $f_*$. -/
private theorem isIso_homologyFunctor_map_app_of_termwise_acyclic
    [HasDerivedCategory (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)] (f : X ⟶ Y)
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite)
    (hacyclic : ∀ n, (modulePushforward B S hS f).rightAcyclic (K.X n))
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (N : ℕ)
    (hUpper : ∀ (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        E).IsQuasicoherentOnSite) →
      E.IsLE d → (Rf.obj E).IsLE (d + N - 1)) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) q).map
      (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
        (ComplexShape.up ℤ)).obj K))) := by
  let F := modulePushforward B S hS f
  let : Rf.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift Rf α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ
  have : Rf.IsTriangulated :=
    DCAG.DerivedAcyclic.isTriangulated_of_isRightDerivedFunctor F Rf α
  let Φ := DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) q
  let a : ℤ := min (q - 1) (q - N)
  let g : _ ⟶ K := K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)
  let v := (HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
    (ComplexShape.up ℤ)).map g
  have hleft : IsIso (Φ.map
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map v)) :=
    DCAG.DerivedAcyclic.isIso_homologyFunctor_map_termwise_stupidTrunc F K a q (by lia)
  have hright : IsIso (Φ.map (Rf.map (DerivedCategory.Qh.map v))) :=
    isIso_homologyFunctor_map_rightDerived_stupidTrunc B S hS Rf (N : ℤ) hUpper K hqc a q (by lia)
  have htail : IsIso (α.app ((HomotopyCategory.quotient _ _).obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE a)))) :=
    DCAG.DerivedAcyclic.isIso_app_of_plus_of_rightAcyclic F Rf α _
      (DCAG.DerivedAcyclic.plus_stupidTruncGE K a)
      (DCAG.DerivedAcyclic.rightAcyclic_stupidTruncGE F K hacyclic a)
  have : IsIso (Φ.map ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map v) ≫
      Φ.map (α.app ((HomotopyCategory.quotient _ _).obj K))) := by
    rw [← Functor.map_comp, α.naturality v, Functor.map_comp]
    change IsIso (Φ.map (α.app ((HomotopyCategory.quotient _ _).obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE a)))) ≫
      Φ.map (Rf.map (DerivedCategory.Qh.map v)))
    infer_instance
  exact IsIso.of_isIso_comp_left
    (Φ.map ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map v))
    (Φ.map (α.app ((HomotopyCategory.quotient _ _).obj K)))

/-- Let $f \colon X \to Y$ be a morphism of algebraic spaces such that $Rf_*$ sends objects of
$D_{QCoh}(X)$ in degrees $\le d$ to degrees $\le d + N - 1$. For a complex $K$ of quasi-coherent
modules which are acyclic for $f_*$, the map $f_*K \to Rf_*K$ is an isomorphism ([Stacks, Tag
0G9N]). -/
theorem isIso_to_rightDerived_of_termwise_acyclic
    [HasDerivedCategory (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)] (f : X ⟶ Y)
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite)
    (hacyclic : ∀ n, (modulePushforward B S hS f).rightAcyclic (K.X n))
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (N : ℕ)
    (hUpper : ∀ (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        E).IsQuasicoherentOnSite) →
      E.IsLE d → (Rf.obj E).IsLE (d + N - 1)) :
    IsIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
      (ComplexShape.up ℤ)).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  exact fun q ↦ isIso_homologyFunctor_map_app_of_termwise_acyclic B S hS f K hqc hacyclic Rf α N
    hUpper q

end AlgebraicGeometry.Space
