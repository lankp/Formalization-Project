/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import SchemeTheory.Descent.EtaleLocal.Characterization

/-!
# Properties of morphisms of algebraic spaces on étale charts

Let `P` be a property of morphisms of schemes that is étale local on the source and target. A
morphism of algebraic spaces over `S` has `P` on every étale chart if and only if it has `P` on one
chart that is surjective onto the source.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart`: this statement.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_representable`: the condition for a morphism
  of representable presheaves.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_relative`: the condition for a representable
  morphism.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A functor maps a commutative square to a commutative square. -/
private theorem map_comp_eq_map_comp {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    {W X Y Z : C} {f : W ⟶ X} {g : X ⟶ Z} {h : W ⟶ Y} {i : Y ⟶ Z} (e : f ≫ g = h ≫ i) :
    T.map f ≫ T.map g = T.map h ≫ T.map i := by
  simpa only [Functor.map_comp] using congrArg T.map e

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty Scheme.{u})
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Two squares of étale charts `h` and `h'` of a morphism have a common refinement `k`, and the
chart of the source of `k` is surjective over that of `h'` if the chart of the source of `h` is
surjective. -/
private theorem exists_etale_refinement {f : F ⟶ G} {U V U' V' : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V}
    {a' : yoneda.obj U' ⟶ F} {b' : yoneda.obj V' ⟶ G} {h' : U' ⟶ V'}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hab : yoneda.map h ≫ b = a ≫ f)
    (ha' : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a')
    (hb' : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b')
    (hab' : yoneda.map h' ≫ b' = a' ≫ f) :
    ∃ (W Z : BigFppfOver B S hS) (u₀ : W ⟶ U) (u : W ⟶ U') (v : Z ⟶ V) (v₀ : Z ⟶ V') (k : W ⟶ Z),
      Etale ((BigFppfOver.toScheme B S hS).map u₀) ∧ Etale ((BigFppfOver.toScheme B S hS).map u) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map u) ∧
      Etale ((BigFppfOver.toScheme B S hS).map v) ∧ Etale ((BigFppfOver.toScheme B S hS).map v₀) ∧
      k ≫ v = u₀ ≫ h ∧ k ≫ v₀ = u ≫ h' := by
  have hw : yoneda.map (ha'.rep.fst' a) ≫ a' = yoneda.map (ha'.rep.snd a) ≫ a :=
    (ha'.rep.isPullback' a).w
  have hcompat : yoneda.map (ha'.rep.snd a ≫ h) ≫ b = yoneda.map (ha'.rep.fst' a ≫ h') ≫ b' := by
    simp only [Functor.map_comp, Category.assoc]
    rw [hab, hab', reassoc_of% hw]
  exact ⟨ha'.rep.pullback a, hb.rep.pullback b', ha'.rep.snd a, ha'.rep.fst' a, hb.rep.fst' b',
    hb.rep.snd b', hb.rep.lift' _ _ hcompat,
    ha'.property a _ _ (ha'.rep.isPullback' a), ha.property a' _ _ (ha'.rep.isPullback' a).flip,
    haSurj.property a' _ _ (ha'.rep.isPullback' a).flip,
    hb'.property b _ _ (hb.rep.isPullback' b').flip,
    hb.property b' _ _ (hb.rep.isPullback' b'), hb.rep.lift'_fst _ _ _, hb.rep.lift'_snd _ _ _⟩

/-- **Stacks 03MJ, equivalence of (1) and (2).** Let `P` be étale local on the source and target. A
morphism of algebraic spaces over `S` has `P` on every étale chart if and only if it has `P` on one
étale chart that is surjective onto the source. -/
@[stacks 03MJ "equivalence of conditions (1) and (2)"]
theorem holdsOnEveryEtaleChart_iff_surjectiveChart
    (hP : IsEtaleLocalOnSourceAndTarget P)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    HoldsOnEveryEtaleChart B S hS P f ↔ HoldsOnSurjectiveEtaleChart B S hS P f := by
  let T := BigFppfOver.toScheme B S hS
  constructor
  · intro hall
    obtain ⟨V, b, hbSurj, hbEtale⟩ := hG.exists_atlas
    obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
      exists_surjective_etale_presentation_lift B S hS hF hG f V b hbSurj hbEtale
    exact ⟨U, V, a, b, α, haEtale, hbEtale, haSurj, hα.symm,
      hall U V a b α haEtale hbEtale hα.symm⟩
  · rintro ⟨U, V, a, b, h, ha, hb, haSurj, hab, hPab⟩ U' V' a' b' h' ha' hb' hab'
    obtain ⟨W, Z, u₀, u, v, v₀, k, hu₀, hu, huSurj, hv, hv₀, hk, hk₀⟩ :=
      exists_etale_refinement B S hS ha hb haSurj hab ha' hb' hab'
    have hPk : P (T.map k) :=
      (IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams (P := P) (T.map h) hP).mp hPab
        (T.map u₀) (T.map v) (T.map k) hu₀ hv (map_comp_eq_map_comp T hk)
    exact (IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram
      (P := P) (T.map h') hP).mpr
        ⟨T.obj W, T.obj Z, T.map u, T.map v₀, T.map k, hu, hv₀, huSurj.surj,
          map_comp_eq_map_comp T hk₀, hPk⟩

/-- An étale chart of a presheaf that `Y` represents is an étale morphism to `Y`. -/
private theorem etale_map_preimage_of_iso {X Y : BigFppfOver B S hS}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : yoneda.obj Y ≅ A) (c : yoneda.obj X ⟶ A)
    (hc : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c) :
    Etale ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (c ≫ e.inv))) := by
  let Q := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have : Q.presheaf.RespectsIso := MorphismProperty.relative_respectsIso Q
  have := (Q.presheaf.cancel_right_of_respectsIso c e.inv).2 hc
  rw [← yoneda.map_preimage (c ≫ e.inv)] at this
  exact this.2 (𝟙 _) (𝟙 _) _ (IsPullback.id_horiz _)

/-- **Stacks 03MJ, representable source and target.** Let `P` be étale local on the source and
target. A morphism of representable presheaves has `P` on every étale chart if and only if the
morphism of schemes that it corresponds to has `P`. -/
@[stacks 03MJ "representable source and target"]
theorem holdsOnEveryEtaleChart_iff_representable
    (hP : IsEtaleLocalOnSourceAndTarget P)
    [F.IsRepresentable] [G.IsRepresentable] (f : F ⟶ G) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      P ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage (F.reprW.hom ≫ f ≫ G.reprW.inv))) := by
  let T := BigFppfOver.toScheme B S hS
  let f₀ := yoneda.preimage (F.reprW.hom ≫ f ≫ G.reprW.inv)
  constructor
  · intro hall
    exact hall F.reprX G.reprX F.reprW.hom G.reprW.hom f₀ (presheaf_etale_of_iso B S hS F.reprW)
      (presheaf_etale_of_iso B S hS G.reprW) (by simp [f₀])
  · intro hf U V a b h ha hb hab
    let a₀ : U ⟶ F.reprX := yoneda.preimage (a ≫ F.reprW.inv)
    let b₀ : V ⟶ G.reprX := yoneda.preimage (b ≫ G.reprW.inv)
    have hcomm : a₀ ≫ f₀ = h ≫ b₀ := by
      apply yoneda.map_injective
      simp [a₀, b₀, f₀, ← hab, Category.assoc]
    exact (IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams (P := P) (T.map f₀) hP).mp hf
      (T.map a₀) (T.map b₀) (T.map h) (etale_map_preimage_of_iso B S hS F.reprW a ha)
      (etale_map_preimage_of_iso B S hS G.reprW b hb) (map_comp_eq_map_comp T hcomm.symm)

/-- A represented base change `t` of a morphism `f` with a square of étale charts over `h : U ⟶ V`,
where `U` is surjective over the source, has a square of étale charts whose upper side is a base
change of `h`. -/
private theorem exists_etale_diagram_of_isPullback {f : F ⟶ G} {U V X Z : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V} {x : yoneda.obj X ⟶ F}
    {g : yoneda.obj Z ⟶ G} {t : X ⟶ Z}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hab : yoneda.map h ≫ b = a ≫ f) (ht : IsPullback x (yoneda.map t) f g) :
    ∃ (W R : BigFppfOver B S hS) (u : W ⟶ U) (r : R ⟶ V) (m : W ⟶ X) (z : R ⟶ Z) (q : W ⟶ R),
      IsPullback u q h r ∧ Etale ((BigFppfOver.toScheme B S hS).map m) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map m) ∧
      Etale ((BigFppfOver.toScheme B S hS).map z) ∧ m ≫ t = q ≫ z := by
  let r := hb.rep.fst' g
  let z := hb.rep.snd g
  let u := Limits.pullback.fst h r
  let q := Limits.pullback.snd h r
  have hcomp : IsPullback (yoneda.map u) (yoneda.map (q ≫ z)) (a ≫ f) g := by
    simpa only [Functor.map_comp, hab] using
      ((IsPullback.of_hasPullback h r).map yoneda).paste_vert (hb.rep.isPullback' g)
  let m := yoneda.preimage (ht.lift (yoneda.map u ≫ a) (yoneda.map (q ≫ z)) hcomp.w)
  have hpm : IsPullback (yoneda.map u) (yoneda.map m) a x := by
    simpa [m] using hcomp.of_bot' ht
  exact ⟨_, _, u, r, m, z, q, IsPullback.of_hasPullback h r, ha.property x _ m hpm,
    haSurj.property x _ m hpm, hb.property g _ z (hb.rep.isPullback' g),
    yoneda.map_injective (by simp [m])⟩

/-- Let `P` be étale local on the source and target. If every represented base change of a
representable morphism has `P`, then the morphism has `P` on every étale chart. -/
private theorem holdsOnEveryEtaleChart_of_relative (hP : IsEtaleLocalOnSourceAndTarget P)
    {f : F ⟶ G} (hrel : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) :
    HoldsOnEveryEtaleChart B S hS P f := by
  intro U V a b h ha hb hab
  let T := BigFppfOver.toScheme B S hS
  let E := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  have : MorphismProperty.IsStableUnderBaseChange E.presheaf :=
    MorphismProperty.relative_isStableUnderBaseChange E
  have hx : E.presheaf (hrel.1.fst b) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (hrel.1.isPullback b).flip hb
  let s := hrel.1.lift a h hab.symm
  have hst : s ≫ hrel.1.snd b = h := hrel.1.lift_snd _ _ _
  have hs : Etale (T.map s) :=
    etale_of_etale_charts B S hS a (hrel.1.fst b) ha hx s (hrel.1.lift_fst _ _ _)
  exact (IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams (P := P)
    (T.map (hrel.1.snd b)) hP).mp (hrel.2 b _ _ (hrel.1.isPullback b))
      (T.map s) (𝟙 (T.obj V)) (T.map h) hs (by infer_instance) (by simp [← T.map_comp, hst])

/-- **Stacks 03MJ, representable morphisms.** Let `P` be étale local on the source and target,
stable under base change and fppf local on the target. A representable morphism of algebraic spaces
has `P` on every étale chart if and only if every represented base change of it has `P`. -/
@[stacks 03MJ "representable morphism"]
theorem holdsOnEveryEtaleChart_iff_relative
    (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (hf : yoneda.relativelyRepresentable f) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  let T := BigFppfOver.toScheme B S hS
  refine ⟨fun hall ↦ ?_, holdsOnEveryEtaleChart_of_relative B S hS P hP⟩
  obtain ⟨U, V, a, b, h, ha, hb, haSurj, hab, hPab⟩ :=
    (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hF hG f).mp hall
  refine MorphismProperty.relative.of_exists (F := yoneda) (P := P.inverseImage T) fun Z g ↦ ?_
  obtain ⟨W, R, u, r, m, z, q, hq, hm, hmSurj, hz, hmt⟩ :=
    exists_etale_diagram_of_isPullback B S hS ha hb haSurj hab (hf.isPullback g)
  exact ⟨_, _, _, hf.isPullback g,
    (IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram
      (P := P) (T.map (hf.snd g)) hP).mpr
      ⟨T.obj W, T.obj R, T.map m, T.map z, T.map q, hm, hz, hmSurj.surj,
        map_comp_eq_map_comp T hmt.symm,
        MorphismProperty.IsStableUnderBaseChange.of_isPullback (hq.map T) hPab⟩⟩

end AlgebraicGeometry.Space

end
