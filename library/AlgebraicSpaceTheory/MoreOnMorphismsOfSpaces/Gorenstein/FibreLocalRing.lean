/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Descent/Germs/GorensteinFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.LocalRingDepth
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.GorensteinPermanence

/-!
# Gorenstein local rings of fibres

## Main definitions

* `HasGorensteinFiberLocalRing`: the local ring of the fibre of a morphism of germs at its point is
  Noetherian and Gorenstein.

## Main results

* `MorphismOfGerms.isEtaleLocalOnSourceAndTarget_of_etale_square`: a property of morphisms of
  schemes at a point which is invariant under commutative squares with étale sides gives a property
  of morphisms of germs which is étale local on source and target.
* `hasGorensteinFiberLocalRing_isEtaleLocalOnSourceAndTarget`: the property above is one of these.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0E13
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace MorphismOfGerms

/-! ### Properties at a point which are invariant under étale squares -/

section

/-- Let `f : U ⟶ Y` be a morphism from an open subscheme of `X` and `G` an open subscheme of
`Y`.  The inverse image of `G`, as an open subscheme of `X`, maps to `U` and to `G`. -/
private theorem exists_image_preimage_hom {X Y : Scheme.{u}} {U : X.Opens} (f : U.toScheme ⟶ Y)
    (G : Y.Opens) : ∃ s : (U.ι ''ᵁ f ⁻¹ᵁ G).toScheme ⟶ U.toScheme, IsOpenImmersion s ∧
      (Etale f → Etale ((U.ι.isoImage (f ⁻¹ᵁ G)).inv ≫ f ∣_ G)) ∧
        s ≫ f = ((U.ι.isoImage (f ⁻¹ᵁ G)).inv ≫ f ∣_ G) ≫ G.ι ∧ s ≫ U.ι = (U.ι ''ᵁ f ⁻¹ᵁ G).ι :=
  ⟨(U.ι.isoImage (f ⁻¹ᵁ G)).inv ≫ (f ⁻¹ᵁ G).ι, inferInstance, fun _ ↦ inferInstance,
    by rw [Category.assoc, Category.assoc, morphismRestrict_ι],
    by rw [Category.assoc, Scheme.Hom.isoImage_inv_ι]⟩

/-- The source of the composition of the representatives `f` and `g` maps to the sources of `f` and
`g`, compatibly with the composition. -/
private theorem exists_compRepresentative_source {X Y Z : GermOfScheme.{u}} (f : Representative X Y)
    (g : Representative Y Z) :
    ∃ (s : (compRepresentative f g).source.toScheme ⟶ f.source.toScheme)
      (q : (compRepresentative f g).source.toScheme ⟶ g.source.toScheme),
      IsOpenImmersion s ∧ (Etale f.hom → Etale q) ∧ q ≫ g.hom = (compRepresentative f g).hom ∧
        s ≫ f.hom = q ≫ g.source.ι ∧
          s ⟨X.point, (compRepresentative f g).mem_source⟩ = ⟨X.point, f.mem_source⟩ ∧
            q ⟨X.point, (compRepresentative f g).mem_source⟩ = ⟨Y.point, g.mem_source⟩ := by
  obtain ⟨s, hs, hq, hsq, hsι⟩ := exists_image_preimage_hom f.hom g.source
  have hsx : s ⟨X.point, (compRepresentative f g).mem_source⟩ = ⟨X.point, f.mem_source⟩ :=
    f.source.ι.isOpenEmbedding.injective
      (congrArg (fun k ↦ k ⟨X.point, (compRepresentative f g).mem_source⟩) hsι)
  refine ⟨s, _, hs, hq, Category.assoc _ _ _, hsq, hsx, g.source.ι.isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun k ↦ k ⟨X.point, (compRepresentative f g).mem_source⟩) hsq).symm.trans
    ((congrArg f.hom hsx).trans f.map_point)

variable (P : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → X → Prop)
  (hP : ∀ {X' X Y' Y : Scheme.{u}} (a : X' ⟶ X) (b : Y' ⟶ Y) (f' : X' ⟶ Y') (f : X ⟶ Y) [Etale a]
    [Etale b], a ≫ f = f' ≫ b → ∀ x : X', P f' x ↔ P f (a x))

include hP

/-- An invariant property at a point holds for all or for none of the representatives of a germ. -/
private theorem iff_of_agreeNear {X Y : GermOfScheme.{u}} {f g : Representative X Y}
    (h : f.AgreeNear g) :
    P f.hom ⟨X.point, f.mem_source⟩ ↔ P g.hom ⟨X.point, g.mem_source⟩ := by
  obtain ⟨W, hxW, hf, hg, hfg⟩ := h
  have H (k : Representative X Y) (hk : W ≤ k.source) :
      P (X.scheme.homOfLE hk ≫ k.hom) ⟨X.point, hxW⟩ ↔ P k.hom ⟨X.point, k.mem_source⟩ :=
    (hP (X.scheme.homOfLE hk) (𝟙 _) _ k.hom (by simp) _).trans
      (iff_of_eq (congrArg (P k.hom) (Scheme.homOfLE_apply' hk X.point hxW)))
  exact (H f hf).symm.trans (hfg ▸ H g hg)

/-- Let `a` and `b` be étale and `f' ≫ b = a ≫ f` as germs.  An invariant property at a point holds
for `f` if and only if it holds for `f'`. -/
private theorem iff_of_comp_eq {X' X Y' Y : GermOfScheme.{u}} (a : Representative X' X)
    (b : Representative Y' Y) (f' : Representative X' Y') (f : Representative X Y)
    (ha : Etale a.hom) (hb : Etale b.hom)
    (h : mk (compRepresentative f' b) = mk (compRepresentative a f)) :
    P f.hom ⟨X.point, f.mem_source⟩ ↔ P f'.hom ⟨X'.point, f'.mem_source⟩ := by
  obtain ⟨W, hxW, h₁, h₂, hW⟩ := mk_eq_mk_iff.mp h
  obtain ⟨s, r, _, -, hr, hsr, hs, -⟩ := exists_compRepresentative_source f' b
  obtain ⟨-, q, -, hq, hqf, -, -, hqx⟩ := exists_compRepresentative_source a f
  have := hq ha
  have H₁ := hP (X'.scheme.homOfLE h₂ ≫ q) b.hom (X'.scheme.homOfLE h₁ ≫ r) f.hom (by
    rw [Category.assoc, Category.assoc, hqf, hr, hW]) ⟨X'.point, hxW⟩
  have H₂ := hP (X'.scheme.homOfLE h₁ ≫ s) b.source.ι (X'.scheme.homOfLE h₁ ≫ r) f'.hom (by
    rw [Category.assoc, Category.assoc, hsr]) ⟨X'.point, hxW⟩
  have hx₁ := (congrArg q (Scheme.homOfLE_apply' h₂ X'.point hxW)).trans hqx
  have hx₂ := (congrArg s (Scheme.homOfLE_apply' h₁ X'.point hxW)).trans hs
  exact (iff_of_eq (congrArg (P f.hom) hx₁)).symm.trans
    (H₁.symm.trans (H₂.trans (iff_of_eq (congrArg (P f'.hom) hx₂))))

/-- Let `P` be a property of a morphism of schemes at a point of its source that is invariant under
commutative squares with étale sides.  The property of a morphism of germs that `P` holds for one of
its representatives is étale local on the source and the target. -/
theorem isEtaleLocalOnSourceAndTarget_of_etale_square :
    IsEtaleLocalOnSourceAndTarget fun {X Y : GermOfScheme.{u}} (f : MorphismOfGerms X Y) ↦
      ∃ g : Representative X Y, mk g = f ∧ P g.hom ⟨X.point, g.mem_source⟩ where
  iff_of_etale_square := by
    rintro X' X Y' Y _ _ f' f ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩ h
    refine ⟨fun ⟨g, hg, hPg⟩ ↦ ?_, fun ⟨g', hg', hPg'⟩ ↦ ?_⟩
    · obtain ⟨g', hg'⟩ := exists_rep f'
      rw [← hg, ← hg', comp_mk, comp_mk] at h
      exact ⟨g', hg', (iff_of_comp_eq P hP a b g' g ha hb h).1 hPg⟩
    · obtain ⟨g, hg⟩ := exists_rep f
      rw [← hg, ← hg', comp_mk, comp_mk] at h
      exact ⟨g, hg, (iff_of_comp_eq P hP a b g' g ha hb h).2 hPg'⟩

/-- The germ of a morphism of schemes `f` at `x` has a representative with the property `P` at `x`
if and only if `f` has it. -/
theorem exists_rep_ofSchemeHom_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (∃ g : Representative ⟨X, x⟩ ⟨Y, f x⟩, mk g = ofSchemeHom f x ∧ P g.hom ⟨x, g.mem_source⟩) ↔
      P f x := by
  let g₀ : Representative ⟨X, x⟩ ⟨Y, f x⟩ := ⟨⊤, trivial, X.topIso.hom ≫ f, rfl⟩
  have h₀ : P g₀.hom ⟨x, trivial⟩ ↔ P f x := hP X.topIso.hom (𝟙 Y) g₀.hom f (by simp [g₀]) _
  exact ⟨fun ⟨g, hg, hPg⟩ ↦ h₀.1 ((iff_of_agreeNear P hP (mk_eq_mk_iff.mp hg)).1 hPg),
    fun h ↦ ⟨g₀, rfl, h₀.2 h⟩⟩

end

end MorphismOfGerms

/-! ### Gorenstein local rings of fibres -/

/-- The local ring of the fibre of a morphism of germs at its distinguished
point is Noetherian and Gorenstein. -/
public abbrev HasGorensteinFiberLocalRing
    {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : MorphismOfGerms.Representative X S,
    MorphismOfGerms.mk g = f ∧
      ∃ h : IsNoetherianRing
          ((g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
            (g.hom.asFiber ⟨X.point, g.mem_source⟩)),
        letI := h
        Dualizing.IsGorensteinLocalRing
          ((g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
            (g.hom.asFiber ⟨X.point, g.mem_source⟩))

/-- Let `f : X ⟶ Y` be étale.  The local ring of `X` at `x` is Noetherian and Gorenstein if and only
if that of `Y` at `f x` is. -/
theorem noetherianGorenstein_iff_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    (∃ hX : IsNoetherianRing (X.presheaf.stalk x),
      @Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) _ hX _) ↔
    (∃ hY : IsNoetherianRing (Y.presheaf.stalk (f x)),
      @Dualizing.IsGorensteinLocalRing (Y.presheaf.stalk (f x)) _ hY _) := by
  have H (_ : IsNoetherianRing (X.presheaf.stalk x))
      (_ : IsNoetherianRing (Y.presheaf.stalk (f x))) :=
    RingHom.isGorensteinLocalRing_iff_of_isEtaleLocalHom (f.stalkMap x).hom
      ⟨Flat.stalkMap f x, FormallyUnramified.stalkMap f x, LocallyOfFiniteType.stalkMap f x⟩
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨(Scheme.isNoetherianRing_stalk_iff_of_etale f x).2 hX, (H _ _).2 h⟩,
    fun ⟨hY, h⟩ ↦ ⟨(Scheme.isNoetherianRing_stalk_iff_of_etale f x).1 hY, (H _ _).1 h⟩⟩

/-- The local ring of the scheme `X` at `x` is Noetherian and Gorenstein. -/
private def IsGorensteinAt (X : Scheme.{u}) (x : X) : Prop :=
  ∃ h : IsNoetherianRing (X.presheaf.stalk x),
    @Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) _ h _

/-- That the local ring of the fibre is Noetherian and Gorenstein is invariant under commutative
squares with étale sides. -/
private theorem isGorensteinAt_fiber_iff_of_etale_square {X' X Y' Y : Scheme.{u}} (a : X' ⟶ X)
    (b : Y' ⟶ Y) (f' : X' ⟶ Y') (f : X ⟶ Y) [Etale a] [Etale b] (h : a ≫ f = f' ≫ b) (x : X') :
    IsGorensteinAt (f'.fiber (f' x)) (f'.asFiber x) ↔
      IsGorensteinAt (f.fiber (f (a x))) (f.asFiber (a x)) := by
  have key {y : Y} (hy : f (a x) = y) (z : f.fiber y) (hz : f.fiberι y z = a x) :
      IsGorensteinAt (f.fiber y) z ↔ IsGorensteinAt (f.fiber (f (a x))) (f.asFiber (a x)) := by
    subst hy
    rw [(f.fiberι _).isEmbedding.injective (hz.trans (f.fiberι_asFiber (a x)).symm)]
  have := etale_fiberMap f' a b f h (f' x)
  refine (noetherianGorenstein_iff_of_etale (fiberMap f' a b f h (f' x)) (f'.asFiber x)).trans
    (key (by rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]) _ ?_)
  have hι : fiberMap f' a b f h (f' x) ≫ f.fiberι (b (f' x)) = f'.fiberι (f' x) ≫ a :=
    Limits.pullback.lift_fst _ _ _
  rw [← Scheme.Hom.comp_apply, hι, Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber]

/-- Having a Noetherian and Gorenstein local ring of the fibre is étale local on the source and the
target. -/
@[stacks 0E13]
theorem hasGorensteinFiberLocalRing_isEtaleLocalOnSourceAndTarget :
    MorphismOfGerms.IsEtaleLocalOnSourceAndTarget (@HasGorensteinFiberLocalRing.{u}) :=
  MorphismOfGerms.isEtaleLocalOnSourceAndTarget_of_etale_square
    (fun f x ↦ IsGorensteinAt (f.fiber (f x)) (f.asFiber x))
    fun a b f' f _ _ h x ↦ isGorensteinAt_fiber_iff_of_etale_square a b f' f h x

/-- If the local ring of the fibre of `f` at `x` is Noetherian, then the germ of `f` at `x` has the
property if and only if this local ring is Gorenstein. -/
theorem hasGorensteinFiberLocalRing_ofSchemeHom_iff_of_isNoetherianRing {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) [h : IsNoetherianRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))] :
    HasGorensteinFiberLocalRing (MorphismOfGerms.ofSchemeHom f x) ↔
      Dualizing.IsGorensteinLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
  (MorphismOfGerms.exists_rep_ofSchemeHom_iff
    (fun f x ↦ IsGorensteinAt (f.fiber (f x)) (f.asFiber x))
    (fun a b f' f _ _ h x ↦ isGorensteinAt_fiber_iff_of_etale_square a b f' f h x) f x).trans
    ⟨fun ⟨_, hG⟩ ↦ hG, fun hG ↦ ⟨h, hG⟩⟩

end AlgebraicGeometry
