/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/Zariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# Zariski descent for quasi-coherent modules

Stacks 023E asserts that for an open covering `S = ⋃ Uᵢ` every quasi-coherent descent datum for
the family `{Uᵢ ⟶ S}` is effective, and that the canonical descent functor of Stacks 023D is
fully faithful.  Its proof appeals to the gluing of sheaves of Sheaves, Section 00AK, and to the
locality of quasi-coherence of Modules, Definition 01BE.  This file supplies the Zariski
counterpart of
`StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/StackReduction.lean`: everything that part
of the argument gives *without* gluing, and the exact reduction of what is left.

## Main definitions

There are no new definitions.

## Main results

* `DCAG.Descent.hom_ext_of_restrictFunctor_map_eq` and
  `DCAG.Descent.hom_ext_of_pullback_map_eq`: a morphism of sheaves of modules on a scheme is
  determined by its restrictions, equivalently by its pullbacks, along a family of open
  immersions whose images cover the scheme.  This is the separatedness half of the gluing of
  Sheaves, Section 00AK.
* `DCAG.Descent.epi_of_restrictFunctor_map_epi`, `DCAG.Descent.epi_of_pullback_map_epi` and
  `DCAG.Descent.epi_of_restrictFunctor_map_epi_opens`: **being an epimorphism is local on the
  scheme**.  A morphism of sheaves of modules whose restriction, equivalently pullback, along
  each member of such a family is an epimorphism is an epimorphism.
* `DCAG.Descent.faithful_toDescentData_of_iSup_opensRange_eq_top`: for such a family the
  functor `CategoryTheory.Pseudofunctor.toDescentData` of
  `AlgebraicGeometry.modulePullbackPseudofunctor` is faithful.
* `DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski` and
  `DCAG.Descent.isQuasicoherent_of_pullback_zariski`: quasi-coherence descends along such a
  family.  This discharges the standing hypothesis of
  `DCAG.Descent.isEffective_of_essImage` and `DCAG.Descent.isEffective_of_essSurj`, so that
  `DCAG.Descent.isEffective_of_essSurj_zariski` and
  `DCAG.Descent.isEffective_of_essSurj_openCover` deduce the effectivity half of Stacks 023E
  from the gluing of *arbitrary* sheaves of modules, with no quasi-coherence side condition.

## What Stacks 023E still needs

The two statements of Stacks 023E are *not* proved here, because the gluing half of Sheaves,
Section 00AK is missing from the library for sheaves of modules on a scheme.  Precisely, for a
family `f i : X i ⟶ S` of open immersions with `⨆ i, (f i).opensRange = ⊤`, what remains is:

* `(AlgebraicGeometry.modulePullbackPseudofunctor.toDescentData f).Full`, equivalently the
  gluing of morphisms: a family of morphisms `M|_{X i} ⟶ N|_{X i}` compatible over the overlaps
  comes from a morphism `M ⟶ N`.  With
  `DCAG.Descent.faithful_toDescentData_of_iSup_opensRange_eq_top` this gives
  `Nonempty (AlgebraicGeometry.canonicalDescentFunctor f).FullyFaithful` through
  `DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_fullyFaithful`.
* `(AlgebraicGeometry.modulePullbackPseudofunctor.toDescentData f).EssSurj`, equivalently the
  gluing of sheaves of modules.  By
  `DCAG.Descent.isEffective_of_essSurj_zariski` this gives the effectivity half outright.

The two gluing statements exist in the library in neighbouring presentations, which is where a
proof should start: `internalHom_glue` and `internalHom_isSheaf` (the latter tagged
`@[stacks 03EM]`), both in
`library/Preliminaries/ModulesOnSites/Presheaf/InternalHom.lean`, prove the gluing of morphisms
of presheaves of modules on an arbitrary ringed site, with restriction taken as the slice-site
pushforward rather than `AlgebraicGeometry.Scheme.Modules.restrictFunctor`;
`TopCat.Sheaf.existsUnique_hom_of_localHom`
(`library/Preliminaries/SheavesOnSpaces/Glueing/MapGluing.lean`, tagged `@[stacks 04TN]`) proves it
for
sheaves of types on a space in exactly the `⨆ i, U i = ⊤` shape used here; and
`library/Preliminaries/SheavesOnSpaces/Glueing/Sheaf.lean` and
`library/Preliminaries/SheavesOnSpaces/Glueing/AlgebraicStructure.lean` (Stacks 00AL and 00AM) glue
sheaves
of types, of abelian groups and of modules over a *fixed* ring from cover data, but not modules over
a structure sheaf.

## Implementation notes

The separatedness statement is proved on sections.  A morphism of sheaves of modules on a scheme
is determined by its maps on sections (`AlgebraicGeometry.Scheme.Modules.hom_ext`), the open `U`
is covered by the opens `(f i).opensRange ⊓ U`, and the restriction of a section of the target to
one of those opens is computed by naturality.  What makes the step from the hypothesis to the
individual open free is that `AlgebraicGeometry.Scheme.Modules.restrictFunctor` is a pushforward
along `AlgebraicGeometry.Scheme.Hom.opensFunctor`, so
`((restrictFunctor f).map φ).app W` is *definitionally* `φ.app (f ''ᵁ W)`; taking `W` to be
`f ⁻¹ᵁ U` and rewriting with
`AlgebraicGeometry.Scheme.Hom.image_preimage_eq_opensRange_inf` lands exactly on the open of the
cover.  The `AlgebraicGeometry.Scheme.Modules.pullback` form is obtained from the `restrictFunctor`
form through `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, at the level of
natural transformations rather than components.

Locality of being an epimorphism is a formal consequence of that separatedness, and of nothing
else.  `CategoryTheory.Epi` is a cancellation property, so a pair of morphisms out of the target
equalised by `φ` is equalised by every restriction of `φ`, each of which cancels it; the
separatedness statement then identifies the two morphisms themselves.  In particular no local
surjectivity criterion for sheaves of modules — an identification of `CategoryTheory.Epi` with
`CategoryTheory.Sheaf.IsLocallySurjective` — is needed, and neither is exactness of the
restriction functor.

Descent of quasi-coherence is obtained from `DCAG.Modules.isQuasicoherent_of_restrict`, which
is stated for a family of *opens* covering the scheme.  Passing from an arbitrary open immersion
`g` to its open image costs one isomorphism: `AlgebraicGeometry.Scheme.Hom.isoOpensRange_inv_comp`
makes `g.opensRange.ι` a composite `g.isoOpensRange.inv ≫ g`, so
`AlgebraicGeometry.Scheme.Modules.restrictFunctorComp` identifies the restriction to the image
with a further restriction of the restriction along `g`, and quasi-coherence of the latter is
`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_restrictFunctor`.

The reductions of Stacks 023T are stated for a variable Grothendieck topology rather than for
the fpqc one; the proofs are those of `StackReduction.lean` with the topology left free, and the
fpqc statements there are the instances at `AlgebraicGeometry.Scheme.fpqcTopology`.

## References

* [Stacks Project, Tag 00AK](https://stacks.math.columbia.edu/tag/00AK)
* [Stacks Project, Tag 023D](https://stacks.math.columbia.edu/tag/023D)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe v u

namespace DCAG.Descent

section Separated

variable {S : Scheme.{u}} {M N : S.Modules}

/-- Restricting a section of the target along an inclusion of opens commutes with a morphism of
sheaves of modules. -/
theorem presheaf_map_app_apply (φ : M ⟶ N) {U V : S.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    N.presheaf.map i.op (φ.app U x) = φ.app V (M.presheaf.map i.op x) :=
  (NatTrans.naturality_apply φ.mapPresheaf i.op x).symm

/-- **Separatedness of morphisms of sheaves of modules for the Zariski topology.**  A morphism of
sheaves of modules on a scheme is determined by its restrictions along a family of open immersions
whose images cover the scheme.

This is the separatedness half of the gluing of Sheaves, Section 00AK, which is what Stacks 023E
appeals to. -/
theorem hom_ext_of_restrictFunctor_map_eq {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.restrictFunctor (f i)).map φ =
      (Scheme.Modules.restrictFunctor (f i)).map ψ) :
    φ = ψ := by
  ext U x
  have hcover : U ≤ ⨆ i, ((f i).opensRange ⊓ U) := by
    simp only [← iSup_inf_eq, hf, top_inf_eq, le_refl]
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} S)
    (fun i ↦ (f i).opensRange ⊓ U) U (fun i ↦ homOfLE inf_le_right) hcover _ _ fun i ↦ ?_
  have h' : φ.app (f i ''ᵁ (f i ⁻¹ᵁ U)) = ψ.app (f i ''ᵁ (f i ⁻¹ᵁ U)) :=
    congrArg (fun θ ↦ Scheme.Modules.Hom.app θ (f i ⁻¹ᵁ U)) (h i)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf] at h'
  rw [presheaf_map_app_apply φ (homOfLE inf_le_right) x,
    presheaf_map_app_apply ψ (homOfLE inf_le_right) x, h']

/-- **Separatedness of morphisms of sheaves of modules for the Zariski topology**, in terms of
pullback rather than restriction.  A morphism of sheaves of modules on a scheme is determined by
its pullbacks along a family of open immersions whose images cover the scheme. -/
theorem hom_ext_of_pullback_map_eq {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.pullback (f i)).map φ = (Scheme.Modules.pullback (f i)).map ψ) :
    φ = ψ := by
  refine hom_ext_of_restrictFunctor_map_eq f hf fun i ↦ ?_
  have key : ∀ θ : M ⟶ N, (Scheme.Modules.restrictFunctor (f i)).map θ =
      (Scheme.Modules.restrictFunctorIsoPullback (f i)).hom.app M ≫
        (Scheme.Modules.pullback (f i)).map θ ≫
          (Scheme.Modules.restrictFunctorIsoPullback (f i)).inv.app N := fun θ ↦ by
    rw [← NatTrans.naturality_assoc]
    simp
  rw [key φ, key ψ, h i]

/-- If morphisms out of `N` are detected by the functors `F i`, then `φ` is an epimorphism as soon
as every `F i` sends it to an epimorphism. -/
private theorem epi_of_forall_map_epi {I : Type v} {D : I → Type*} [∀ i, Category (D i)]
    (F : ∀ i, S.Modules ⥤ D i) (φ : M ⟶ N)
    (hext : ∀ {Q : S.Modules} {u v : N ⟶ Q}, (∀ i, (F i).map u = (F i).map v) → u = v)
    (h : ∀ i, Epi ((F i).map φ)) : Epi φ :=
  ⟨fun {_} _ _ huv ↦ hext fun i ↦ (cancel_epi ((F i).map φ)).mp <| by
    rw [← Functor.map_comp, ← Functor.map_comp, huv]⟩

/-- **Being an epimorphism is local on a scheme**, in terms of pullback rather than restriction.
If the pullback of `φ : M ⟶ N` along each member of a family of open immersions whose images
cover the scheme is an epimorphism, then `φ` is an epimorphism. -/
theorem epi_of_pullback_map_epi {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (φ : M ⟶ N)
    (h : ∀ i, Epi ((Scheme.Modules.pullback (f i)).map φ)) : Epi φ := by
  exact epi_of_forall_map_epi (fun i ↦ Scheme.Modules.pullback (f i)) φ
    (hom_ext_of_pullback_map_eq f hf) h

end Separated

section Faithful

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}

/-- Every member of a family of morphisms belonging to the Zariski precoverage is an open
immersion. -/
theorem isOpenImmersion_of_mem_zariskiPrecoverage {f : ∀ i, X i ⟶ S}
    (hf : Presieve.ofArrows X f ∈ Scheme.zariskiPrecoverage.{u} S) (i : I) :
    IsOpenImmersion (f i) :=
  ((Scheme.ofArrows_mem_precoverage_iff _).1 hf).2 i

/-- The images of a family of morphisms belonging to the Zariski precoverage cover the target.
This is the lattice form of the joint surjectivity half of the membership. -/
theorem iSup_opensRange_eq_top_of_mem_zariskiPrecoverage {f : ∀ i, X i ⟶ S}
    [∀ i, IsOpenImmersion (f i)]
    (hf : Presieve.ofArrows X f ∈ Scheme.zariskiPrecoverage.{u} S) :
    ⨆ i, (f i).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 hf).1 x
  exact Opens.mem_iSup.2 ⟨i, hi⟩

/-- **Faithfulness of the descent functor for a Zariski covering family.**  For a family of open
immersions whose images cover the target, the canonical descent functor of
`AlgebraicGeometry.modulePullbackPseudofunctor` on all sheaves of modules is faithful. -/
theorem faithful_toDescentData_of_iSup_opensRange_eq_top (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) :
    (modulePullbackPseudofunctor.toDescentData f).Faithful where
  map_injective {_M _N _φ _ψ} h :=
    hom_ext_of_pullback_map_eq f hf fun i ↦ congrArg (fun θ ↦ θ.hom i) h

end Faithful

section Quasicoherent

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}

/-- Quasi-coherence of the restriction of a module along an open immersion is quasi-coherence of
its restriction to the open image. -/
theorem isQuasicoherent_restrict_opensRange_ι {Z : Scheme.{u}} (g : Z ⟶ S) [IsOpenImmersion g]
    (M : S.Modules) (h : ((Scheme.Modules.restrictFunctor g).obj M).IsQuasicoherent) :
    ((Scheme.Modules.restrictFunctor g.opensRange.ι).obj M).IsQuasicoherent := by
  have := h
  exact isQuasicoherent_of_iso
    (((Scheme.Modules.restrictFunctorCongr g.isoOpensRange_inv_comp).symm ≪≫
      Scheme.Modules.restrictFunctorComp g.isoOpensRange.inv g).app M).symm
    (show ((Scheme.Modules.restrictFunctor g.isoOpensRange.inv).obj
      ((Scheme.Modules.restrictFunctor g).obj M)).IsQuasicoherent from inferInstance)

/-- **Descent of quasi-coherence along a Zariski covering family.**  A sheaf of modules on a
scheme whose restriction along each member of a family of open immersions with covering images is
quasi-coherent is itself quasi-coherent.

This is Stacks 01BE's locality of quasi-coherence, in the form in which an arbitrary covering
family rather than a family of opens presents it. -/
theorem isQuasicoherent_of_restrictFunctor_zariski (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (M : S.Modules)
    (h : ∀ i, ((Scheme.Modules.restrictFunctor (f i)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  DCAG.Modules.isQuasicoherent_of_restrict M (fun i ↦ (f i).opensRange) hf
    fun i ↦ isQuasicoherent_restrict_opensRange_ι (f i) M (h i)

/-- **Descent of quasi-coherence along a Zariski covering family**, in terms of pullback rather
than restriction.  This is the hypothesis of `DCAG.Descent.isEffective_of_essImage` and
`DCAG.Descent.isEffective_of_essSurj`, discharged for a Zariski covering family. -/
theorem isQuasicoherent_of_pullback_zariski (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (M : S.Modules)
    (h : ∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  isQuasicoherent_of_restrictFunctor_zariski f hf M fun i ↦
    isQuasicoherent_of_iso ((Scheme.Modules.restrictFunctorIsoPullback (f i)).app M).symm (h i)

/-- **The effectivity half of Stacks 023E, reduced to the gluing of arbitrary sheaves of
modules.**  For a family of open immersions whose images cover the target, essential surjectivity
of `CategoryTheory.Pseudofunctor.toDescentData` of
`AlgebraicGeometry.modulePullbackPseudofunctor` — which is about *all* sheaves of modules — already
gives effectivity of every quasi-coherent descent datum, with no further hypothesis: the module
produced on the base is quasi-coherent by
`DCAG.Descent.isQuasicoherent_of_pullback_zariski`. -/
theorem isEffective_of_essSurj_zariski (f : ∀ i, X i ⟶ S) [∀ i, IsOpenImmersion (f i)]
    (hf : ⨆ i, (f i).opensRange = ⊤)
    [(modulePullbackPseudofunctor.toDescentData f).EssSurj]
    (D : QuasicoherentDescentData f) : D.IsEffective :=
  isEffective_of_essSurj (isQuasicoherent_of_pullback_zariski f hf) D

end Quasicoherent

end DCAG.Descent

end

end
