/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.RingTheory.CompleteIntersection.Defs
public import StacksFrontier.RingTheory.LocalCompleteIntersection.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.ExtSheaves

/-!
# The definitions of local complete intersections that the statements of [Lan26l] use

The vocabulary of the statements of [Lan26l] on schemes: the definitions those statements
mention, and nothing else.  Their API is in
`FourierMukai/ForStacks/AlgebraicGeometry/LocalCompleteIntersection.lean` and
`FourierMukai/ForStacks/AlgebraicGeometry/DerivedSupport.lean`, which import this file.

## Main definitions

* `AlgebraicGeometry.Scheme.IsLocalCompleteIntersectionOver`: a scheme over a field `k` all of
  whose local rings are complete intersections over `k`.
* `AlgebraicGeometry.Scheme.IsLocalCompleteIntersection`: a locally Noetherian scheme all of
  whose local rings are complete intersections.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp`: the support of an object of the derived
  category of modules on a scheme, the union of the supports of its cohomology sheaves.
* `AlgebraicGeometry.Scheme.stalkStructureMap`: the ring map $k \to \mathcal{O}_{X,x}$ of a
  scheme over a field $k$.
* `AlgebraicGeometry.Scheme.residueFieldAlgebraOfStalkStructureMap`: the $k$-algebra structure of
  the residue field $\kappa(x)$ along it.
* `FourierMukai.CompleteIntersection.skyscraperObj`: the object
  $\mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of $D(X)$.
* `FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf`: the object
  $\mathbf{R}i_*\mathcal{O}_Z$ of $D(Y)$ for a morphism $i \colon Z \to Y$.
* `FourierMukai.CompleteIntersection.hochschildSheaf`: the module
  $\Delta^*\mathcal{E}xt^2(\mathbf{R}\Delta_*\mathcal{O}_X, \mathbf{R}\Delta_*\mathcal{O}_X)$ on $X$
  for the diagonal $\Delta$ of a morphism $X \to S$.
* `FourierMukai.CompleteIntersection.AreFourierMukaiPartners`: Fourier–Mukai $S$-partners.

## Implementation notes

Complete intersections over a field are AxiomMath's `IsCompleteIntersection` (Stacks, Tag 00SD),
complete intersection local rings are AxiomMath's
`LocalCompleteIntersection.IsCompleteIntersectionRing` (Stacks, Tag 09Q3 (1)), and the support of
a module is AxiomMath's `SheafOfModules.supp` (Stacks, Tag 056J).  The integral transform with a
kernel is AxiomMath's `AlgebraicGeometry.fourierMukai` (Stacks, Tag 0FYQ), and
$D^b_{\mathrm{coh}}$ is AxiomMath's `AlgebraicGeometry.boundedCoherentDerived`.  The derived
category of `X.Modules` is taken in its standard model, as in AxiomMath.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.2, §2.4, §2.7,
  Lemma 3.1 and Lemma 5.2.
* [Stacks Project, Tags 00SD, 09Q3, 0FYQ](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- The ring map $k \to \mathcal{O}_{X,x}$ of a scheme $f \colon X \to \operatorname{Spec}(k)$
over a field at a point $x$: the map $k \to \Gamma(X, \mathcal{O}_X)$ followed by the germ at
$x$.  The $k$-vector space structures of [Lan26l, Lemma 3.1] on modules over
$\mathcal{O}_{X,x}$ are taken along it. -/
noncomputable def stalkStructureMap (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom

/-- The $k$-algebra structure of the residue field $\kappa(x)$ of a point $x$ of a scheme
$f \colon X \to \operatorname{Spec}(k)$ over a field: the ring map $k \to \mathcal{O}_{X,x}$ of
`stalkStructureMap` followed by the residue map.  It is not an instance, as it depends on $f$. -/
@[instance_reducible]
noncomputable def residueFieldAlgebraOfStalkStructureMap (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.residueField x) :=
  ((X.residue x).hom.comp (stalkStructureMap k f x)).toAlgebra

/-- A scheme $X$ over a field $k$ is a **local complete intersection over $k$** if the local
ring $\mathcal{O}_{X,x}$ is a complete intersection over $k$ for every point $x$ of $X$: it is
the quotient of a regular local $k$-algebra essentially of finite type by an ideal generated by
a regular sequence (Stacks, Tag 00SD).  The local ring is a $k$-algebra through the structure
morphism `f`.

This is the definition of [Lan26l, §2.4]: "A finitely presented $k$-scheme $X$ is a local
complete intersection over $k$ if each $\mathcal{O}_{X,x}$ is a complete intersection over
$k$". -/
def IsLocalCompleteIntersectionOver (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ x : X,
    letI : Algebra k (X.presheaf.stalk x) := (stalkStructureMap k f x).toAlgebra
    IsCompleteIntersection k (X.presheaf.stalk x)

/-- A locally Noetherian scheme $X$ is a **local complete intersection** if the local ring
$\mathcal{O}_{X,x}$ is a complete intersection for every point $x$ of $X$: its completion is a
quotient of a regular local ring by an ideal generated by a regular sequence (Stacks, Tag 09Q3).

For a Noetherian scheme this is the definition of [Lan26l, §2.4]: "we say a Noetherian scheme
$X$ is a local complete intersection if $\mathcal{O}_{X,x}$ is a complete intersection for all
$x\in |X|$". -/
def IsLocalCompleteIntersection (X : Scheme.{u}) [IsLocallyNoetherian X] : Prop :=
  ∀ x : X, LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)

/-- The **support** of an object $E$ of the derived category $D(X)$ of $\mathcal{O}_X$-modules
on a scheme $X$: the union of the supports of its cohomology sheaves,
$\operatorname{Supp}(E)=\bigcup_{j\in\mathbb{Z}}\operatorname{Supp}(\mathcal{H}^j(E))$
([Lan26l, §2.2]). -/
def Modules.derivedSupp {X : Scheme.{u}} (E : DerivedCategory X.Modules) : Set X :=
  ⋃ j : ℤ, SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E)

end AlgebraicGeometry.Scheme

namespace FourierMukai.CompleteIntersection

open AlgebraicGeometry

/-- The object $Ri_*\mathcal{O}_Z$ of $D(Y)$ for a morphism $i \colon Z \to Y$. -/
noncomputable def derivedPushforwardStructureSheaf {Z Y : Scheme.{u}} (i : Z ⟶ Y) :
    DerivedCategory Y.Modules :=
  (derivedPushforwardModules i).obj ((DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit Z.ringCatSheaf))

/-- The object $\mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of $D(X)$, for a
point $x$ of a scheme $X$ with canonical morphism
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ ([Lan26l, Lemma 3.1]). -/
noncomputable def skyscraperObj (X : Scheme.{u}) (x : X) : DerivedCategory X.Modules :=
  derivedPushforwardStructureSheaf (X.fromSpecResidueField x)

/-- The module $\mathcal{V} := \Delta^*\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X,
R\Delta_*\mathcal{O}_X)$ on $X$, for the diagonal $\Delta \colon X \to X \times_S X$ of a morphism
$f \colon X \to S$ ([Lan26l, Lemma 5.2]).  Here $\Delta^*$ is the pullback of modules and the sheaf
Ext is formed in $D(X \times_S X)$. -/
noncomputable def hochschildSheaf {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  (Scheme.Modules.pullback (Limits.pullback.diagonal f)).obj
    (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
      (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f))
      (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f)) 2)

/-- Morphisms $f_i \colon Y_i \to S$, $i = 1, 2$, of schemes are **Fourier–Mukai $S$-partners** if
there is a kernel $E \in D^b_{\mathrm{coh}}(Y_1 \times_S Y_2)$ whose integral transform
$\Phi_E = \mathbf{R}(p_2)_*(\mathbf{L}(p_1)^*(-) \otimes^{\mathbf{L}} E)$ restricts to an
equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ ([Lan26l, §2.7]). -/
def AreFourierMukaiPartners {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) : Prop :=
  ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
    ∃ h : ∀ M : BoundedCoherentDerived Y₁,
      boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
      (fourierMukaiOn f₁ f₂ E (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
        h).IsEquivalence

end FourierMukai.CompleteIntersection
