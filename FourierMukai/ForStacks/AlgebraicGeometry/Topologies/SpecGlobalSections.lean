/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Size.OpenCover
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf

/-!
# The affine objects of the big fppf site as spectra

An object of the big fppf site over `S` with affine underlying scheme `V` is isomorphic, in the
site, to the spectrum of `Γ(V, 𝒪_V)`.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.specGlobalSections`: the object `Spec Γ(V, 𝒪_V)`.
* `AlgebraicGeometry.BigFppfOver.specGlobalSectionsIso`: the isomorphism `Spec Γ(V, 𝒪_V) ≅ V`.

## Main results

* `AlgebraicGeometry.BigFppfOver.toScheme_map_specGlobalSectionsIso_conj`: a morphism `g : V' ⟶ V`
  corresponds to the spectrum of `Γ(V, 𝒪_V) ⟶ Γ(V', 𝒪_{V'})`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The spectrum of the global functions of an affine object of the big fppf site, as an object of
the site. -/
def specGlobalSections (V : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj V)] :
    BigFppfOver B S hS :=
  Over.mk (Y := B.obj
      ((Scheme.size_congr ((toScheme B S hS).obj V).isoSpec).symm.trans_lt V.left.2))
    (ObjectProperty.homMk ((toScheme B S hS).obj V).isoSpec.inv ≫ V.hom)

/-- An affine object of the big fppf site is the spectrum of its global functions. -/
def specGlobalSectionsIso (V : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj V)] :
    specGlobalSections V ≅ V :=
  Over.isoMk (ObjectProperty.isoMk _ ((toScheme B S hS).obj V).isoSpec.symm) rfl

instance isAffine_toScheme_specGlobalSections (V : BigFppfOver B S hS)
    [IsAffine ((toScheme B S hS).obj V)] :
    IsAffine ((toScheme B S hS).obj (specGlobalSections V)) :=
  inferInstanceAs (IsAffine (Spec _))

/-- Under the isomorphisms `Spec Γ(V, 𝒪_V) ≅ V`, a morphism `g : V' ⟶ V` of affine objects of the
big fppf site is the spectrum of the map `Γ(V, 𝒪_V) ⟶ Γ(V', 𝒪_{V'})` it induces. -/
theorem toScheme_map_specGlobalSectionsIso_conj {V V' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj V)] [IsAffine ((toScheme B S hS).obj V')] (g : V' ⟶ V) :
    (toScheme B S hS).map ((specGlobalSectionsIso V').hom ≫ g ≫ (specGlobalSectionsIso V).inv) =
      Spec.map ((toScheme B S hS).map g).appTop := by
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc]
  change (((toScheme B S hS).obj V').isoSpec.inv ≫ _) ≫ ((toScheme B S hS).obj V).isoSpec.hom = _
  rw [← Scheme.isoSpec_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AlgebraicGeometry.BigFppfOver
