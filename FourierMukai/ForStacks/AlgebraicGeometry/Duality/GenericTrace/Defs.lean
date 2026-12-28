/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QcqsTrace

/-!
# The trace of duality at the generic points

## Main definitions

* `AlgebraicGeometry.IsTraceFamily`: a family of generic elements of $H^m(g^!\omega)$ corresponds to
  a linear map from the rational functions on the source to the generic stalk of $H^m(\omega)$.
-/

public section

open CategoryTheory TopologicalSpace Stacks.ModuleSkyscraper
open Stacks.Duality AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V]
  [QuasiSeparatedSpace V] {ω : quasiCoherentDerivedCategory W}

/-- Let `K` be the function field of `W` and `L` the ring of rational functions on `V`.  The family
`t` of elements of the stalks of $H^m(g^!\omega)$ at the generic points of `V` corresponds to the
`K`-linear map `φ` from `L` to the stalk of $H^m(\omega)$ at the generic point of `W`: for every `l`
in `L`, the trace $\mathbf{R}g_*g^!\omega \to \omega$ maps the element with components
$l_\zeta t_\zeta$ to $\varphi(l)$. -/
@[expose] def IsTraceFamily (g : V ⟶ W)
    (hg : IsMaximallyDominating g) (m : ℤ)
    (t : ∀ ζ : genericPoints V,
      (modulesStalkFunctor V ζ.1).obj (cohomologySheaf ((properShriek g).obj ω).obj m))
    (φ : letI : Algebra W.functionField V.GenericFunctions :=
        (g.functionFieldPullback hg).hom.toAlgebra
      V.GenericFunctions →ₗ[W.functionField]
        (modulesStalkFunctor W (genericPoint W)).obj (cohomologySheaf ω.obj m)) : Prop :=
  ∀ (l : V.GenericFunctions)
    (u : (modulesStalkFunctor W (genericPoint W)).obj
      (cohomologySheaf ((pushforwardQCoh g).obj ((properShriek g).obj ω)).obj m)),
    (∀ ζ : genericPoints V, ∃ e : g ζ.1 ⤳ genericPoint W,
      pushforwardStalkMap g _ ζ.1 m (specializationMap _ e u) = l ζ • t ζ) →
    (modulesStalkFunctor W (genericPoint W)).map
      ((DerivedCategory.homologyFunctor W.Modules m).map ((qcqsTrace g).app ω).hom) u = φ l

end AlgebraicGeometry
