/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/RestrictStalkDepth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs

/-!
# Stalks of a restriction and of a direct image along an open immersion: support and depth

Let `f : X ⟶ Y` be an open immersion of schemes and `M` an `𝒪_Y`-module. Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso` identifies the stalk of `M.restrict f`
at `x` with the stalk of `M` at `f x` as abelian groups, and `Scheme.Hom.stalkMap` identifies
`𝒪_{Y, f x}` with `𝒪_{X, x}` as rings. This file records that the first identification is
semilinear over the second, and draws the two consequences that read a pointwise condition on a
module through a restriction: the support of `M.restrict f` is the preimage of the support of
`M`, and the depth of the stalk of `M.restrict f` at `x` over `𝒪_{X, x}` is the depth of the
stalk of `M` at `f x` over `𝒪_{Y, f x}`. The depth statement is what licenses reading
`depth_{𝒪_{X, x}}(ℱ_x)` on an open subscheme: for `ℱ` a module on an open `U ⊆ X` and `x ∈ U`,
the depth computed on `U` and the depth computed after restricting `U` further to an open
neighbourhood of `x` agree.

The second half of the file does the same for the direct image. For an arbitrary morphism of
schemes `f : X ⟶ Y` and an `𝒪_X`-module `F`, the sections of `f_*F` over an open `V` of `Y` are
the sections of `F` over `f⁻¹V`, with a section of `𝒪_Y` acting through `f^♯`, so the germ map
`(f_*F)_{f x} ⟶ F_x` is defined with no hypothesis on `f`; it is semilinear over `f^♯_x`, and
bijective as soon as the underlying map of `f` is inducing. Along an open immersion the same two
consequences follow: `f x` lies in the support of `f_*F` exactly when `x` lies in the support of
`F`, and the two stalks have the same depth.

That direct-image form is the one that reads a pointwise condition on a module across an
*isomorphism* of schemes, such as a transport along `AlgebraicGeometry.Scheme.isoSpec` or
`AlgebraicGeometry.Scheme.Hom.isoOpensRange`, where the module is carried forward rather than
pulled back; the restriction statement does not apply to it, the two functors being different.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.instModuleStalk`: the module structure of a stalk over the
  stalk of the structure sheaf, with the unification Mathlib's instance leaves to the caller
  already performed.

## Implementation notes

Mathlib endows the stalk of a presheaf of modules with a module structure over the stalk of the
sheaf of rings, but for a module on a scheme the two presheaves involved are related by a
`forget₂` that instance resolution does not see through at reducible transparency.
`instModuleStalk` is that same instance with the unification performed once, so that `•` and
`Module.depth` read on stalks without a local `letI`.

The semilinearity is proved on germs. Every element of a stalk is the germ of a section over
some open neighbourhood, and the two neighbourhoods involved — one in `X` for the module
element, one in `Y` for the scalar — are shrunk to a single `U : X.Opens` with the scalar read
over `f ''ᵁ U`. There `Scheme.Modules.restrictAppIso` identifies `Γ(M.restrict f, U)` with
`Γ(M, f ''ᵁ U)`, and the two actions differ by `f.appIso U`, which is
`Scheme.Modules.smul_restrictAppIso_hom_apply`; the germ of `(f.appIso U).hom s` is the image
of the germ of `s` under `f.stalkMap x`, because `Scheme.Hom.appIso_hom` factors `f.appIso U`
through `f.app (f ''ᵁ U)`. The depth statement is then
`Module.depth_eq_of_semilinearEquiv`, with the maximal ideal of `𝒪_{X, x}` carried onto that of
`𝒪_{Y, f x}` by `IsLocalRing.map_ringEquiv_maximalIdeal`.

The direct image needs no comparison of sections: the underlying presheaf of `f_*F` *is* the
topological pushforward of the underlying presheaf of `F`, so Mathlib's
`TopCat.Presheaf.stalkPushforward` states the comparison with no transport, and the scalar
action on the sections of `f_*F` *is* the action through `f^♯` by definition; the one `map_smul`
to check is the single germ computation `AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply`.

Its depth statement asks for an open immersion and not merely an inducing map. Bijectivity of
the comparison needs only that the underlying map is inducing
(`TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing`), and that is all the
support statement uses; the depth statement additionally needs `f^♯_x` to be invertible, the two
depths being taken over *different* rings and `Module.depth` transporting along a semilinear
isomorphism only when the ring map is one. An open immersion supplies both.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The stalk of a module on a scheme is a module over the stalk of the structure sheaf. This
is Mathlib's instance on the stalk of a presheaf of modules, with the `forget₂` that instance
resolution does not see through supplied. -/
public instance instModuleStalk {X : Scheme.{u}} (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

section Congr

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The stalk at `x` of a morphism of modules on a scheme, as a map of abelian groups. -/
public abbrev stalkMapOfHom (φ : F ⟶ G) (x : X) :
    F.presheaf.stalk x ⟶ G.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} x).map ((toPresheaf X).map φ)

/-- A morphism of modules on a scheme is linear on stalks over the stalk of the structure
sheaf: both the scalar and the module element are germs, and the morphism is linear on
sections. -/
public lemma stalkMapOfHom_smul (φ : F ⟶ G) (x : X) (r : X.presheaf.stalk x)
    (z : F.presheaf.stalk x) :
    (stalkMapOfHom φ x) (r • z) = r • (stalkMapOfHom φ x) z := by
  obtain ⟨U₁, hxU₁, r₁, hr₁⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨U, hUU₁, hxU, t, hz⟩ := TopCat.Presheaf.exists_le_germ_eq F.presheaf z hxU₁
  set r₀ : Γ(X, U) := X.presheaf.map (homOfLE hUU₁).op r₁ with hr₀
  have hr : X.presheaf.germ U x hxU r₀ = r := by
    rw [hr₀, X.presheaf.germ_res_apply (homOfLE hUU₁) x hxU, hr₁]
  have hgermF : ∀ w : Γ(F, U), (stalkMapOfHom φ x) (F.presheaf.germ U x hxU w) =
      G.presheaf.germ U x hxU ((φ.val.app (op U)).hom w) := fun w =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((toPresheaf X).map φ) w
  have hsmulF : F.presheaf.germ U x hxU (r₀ • t) =
      X.presheaf.germ U x hxU r₀ • F.presheaf.germ U x hxU t :=
    PresheafOfModules.germ_smul F.val x U hxU r₀ t
  set w : Γ(G, U) := (φ.val.app (op U)).hom t with hw
  have hlin : (φ.val.app (op U)).hom (r₀ • t) = r₀ • w :=
    (φ.val.app (op U)).hom.map_smul r₀ t
  have hsmulG : G.presheaf.germ U x hxU (r₀ • w) =
      X.presheaf.germ U x hxU r₀ • G.presheaf.germ U x hxU w :=
    PresheafOfModules.germ_smul G.val x U hxU r₀ w
  rw [← hr, ← hz, ← hsmulF, hgermF, hgermF, hlin, ← hw]
  exact hsmulG

end Congr

end AlgebraicGeometry.Scheme.Modules

end
