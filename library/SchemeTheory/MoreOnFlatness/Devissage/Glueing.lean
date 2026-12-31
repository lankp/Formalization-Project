/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Glueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.Descent.Germs.EtaleFibreSupportDimension
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.BaseChangeAt
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalMorphismIrreducibleOpen
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.PurelyTranscendental
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.SmoothFibreIrreducibleOpen
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Schemes.IdealSheafEqToHom

/-!
# Elementary étale neighbourhoods and one-step dévissages

Let $(Z, Y, i, π, G, z, y)$ be a one-step dévissage of $F/X/S$ at $x$, let $(Y', y') → (Y, y)$ and
$(S', s') → (S, s)$ be elementary étale neighbourhoods and let $Y' → S'$ be a morphism over $Y → S$
that maps $y'$ to $s'$. There are elementary étale neighbourhoods $(S'', s'') → (S', s')$ and
$(X'', x'') → (X, x)$ and an affine open subscheme $Y''$ of $Y' ×_{S'} S''$ such that $Z ×_Y Y''$
and the inverse image of $G$ are a one-step dévissage of the inverse image of $F$ on $X''$ over
$S''$ at $x''$.

## Main results

* `AlgebraicGeometry.exists_oneStepDevissageAt_of_etaleNeighborhood`: the statement above
* `AlgebraicGeometry.smooth_of_etale_square`: a morphism between étale schemes over $Y$ and over $S$
  that lies over a smooth morphism $Y → S$ is smooth

## References

* [Stacks Project, Tag 05HE](https://stacks.math.columbia.edu/tag/05HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Étale morphisms and open immersions -/

/-- If a composite `r ≫ g` is étale and `g` is étale, then `r` is étale. -/
private theorem etale_of_comp_eq {A B C : Scheme.{u}} (r : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C}
    (hk : r ≫ g = k) [Etale k] [Etale g] : Etale r := by
  subst hk
  exact Etale.of_comp r g

/-- A monomorphism `r` whose composite with an étale `g` is étale is an open immersion. -/
private theorem isOpenImmersion_of_mono_of_comp_eq_etale {A B C : Scheme.{u}} (r : A ⟶ B)
    (g : B ⟶ C) {k : A ⟶ C} (hk : r ≫ g = k) [Mono r] [Etale k] [Etale g] :
    IsOpenImmersion r := by
  have := etale_of_comp_eq r g hk
  exact IsOpenImmersion.of_flat_of_mono r

/-- In a commutative square `v ≫ g = h ≫ u` with `v` and `u` étale and `g` smooth, the morphism `h`
is smooth. -/
theorem smooth_of_etale_square
    {V Y U S : Scheme.{u}} (v : V ⟶ Y) (g : Y ⟶ S) (u : U ⟶ S)
    (h : V ⟶ U) [Etale v] [Smooth g] [Etale u]
    (hc : v ≫ g = h ≫ u) : Smooth h := by
  let r : V ⟶ pullback u (v ≫ g) := pullback.lift h (𝟙 V) (by simpa using hc.symm)
  have hr : r ≫ pullback.snd u (v ≫ g) = 𝟙 V := pullback.lift_snd _ _ _
  have : Mono r := mono_of_mono_fac hr
  have := isOpenImmersion_of_mono_of_comp_eq_etale r _ hr
  have : Smooth (pullback.fst u (v ≫ g)) := inferInstance
  have : Smooth (r ≫ pullback.fst u (v ≫ g)) := inferInstance
  rwa [pullback.lift_fst] at this

/-- Let `k` and `e` be open immersions to `V` and `W` over an open immersion to `U`. An open
subscheme `P` of a fibre product of `V₀` and `W` over `U₀` whose map to `W` factors through `B` is
an open subscheme of `V ×[U] B`. -/
private lemma isOpenImmersion_pullback_lift {P B U U₀ V V₀ W : Scheme.{u}} {h : V ⟶ U} {b : B ⟶ U}
    {h₀ : V₀ ⟶ U₀} {w : W ⟶ U₀} [Etale w] [Etale b] {t : P ⟶ pullback h₀ w} [IsOpenImmersion t]
    {k : V₀ ⟶ V} [IsOpenImmersion k] {c : P ⟶ B} {e : B ⟶ W} (hc : c ≫ e = t ≫ pullback.snd h₀ w)
    (H : (t ≫ pullback.fst h₀ w ≫ k) ≫ h = c ≫ b) : IsOpenImmersion (pullback.lift _ _ H) := by
  have : Mono (pullback.lift _ _ H) := ⟨fun g g' E ↦ by
    have h₁ := E =≫ pullback.fst h b
    have h₂ := (E =≫ pullback.snd h b) =≫ e
    simp only [Category.assoc, pullback.lift_fst] at h₁
    simp only [Category.assoc, pullback.lift_snd, hc] at h₂
    refine (cancel_mono t).1 (pullback.hom_ext ((cancel_mono k).1 ?_) ?_) <;>
      simpa only [Category.assoc]⟩
  exact isOpenImmersion_of_mono_of_comp_eq_etale _ _ (pullback.lift_fst _ _ H)

/-! ### Residue fields -/

/-- Let `α ≫ β = γ ≫ δ` be a square of fields with `β` and `γ` isomorphisms. If the source of `α` is
algebraically closed in its target, then so is the source of `δ`. -/
private theorem isAlgClosedIn_of_isIso_square {K E K' E' : Type u} [Field K] [Field E] [Field K']
    [Field E'] {α : CommRingCat.of K ⟶ CommRingCat.of E}
    {β : CommRingCat.of E ⟶ CommRingCat.of E'}
    {γ : CommRingCat.of K ⟶ CommRingCat.of K'} {δ : CommRingCat.of K' ⟶ CommRingCat.of E'}
    (hβ : IsIso β) (hγ : IsIso γ) (hsq : α ≫ β = γ ≫ δ)
    (h : letI := α.hom.toAlgebra; IsAlgClosedIn K E) :
    letI := δ.hom.toAlgebra
    IsAlgClosedIn K' E' := by
  let := α.hom.toAlgebra
  let := δ.hom.toAlgebra
  exact IsAlgClosedIn.of_ringEquiv_square (asIso γ).commRingCatIsoToRingEquiv
    (asIso β).commRingCatIsoToRingEquiv (fun a ↦ congr($(hsq).hom a)) h

/-- Let `i ≫ f = j ≫ g` with `i` and `g` inducing isomorphisms of residue fields at `p` and at
`t = j p`. If the residue field at `s = g t` is algebraically closed in that at `x = i p`, then the
one at `t` is so in that at `p`. -/
private lemma isAlgClosedIn_residueField_of_comm {P X Y S : Scheme.{u}} {i : P ⟶ X} {j : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (w : i ≫ f = j ≫ g) {s : S} {t : Y} {x : X} {p : P} (ht : g t = s)
    (hx : f x = s) (hj : j p = t) (hi : i p = x) (hg : IsIso (g.residueFieldMap t))
    (hp : IsIso (i.residueFieldMap p))
    (h : letI : Algebra (S.residueField s) (X.residueField x) :=
        ((S.residueFieldCongr hx).inv ≫ f.residueFieldMap x).hom.toAlgebra
      IsAlgClosedIn (S.residueField s) (X.residueField x)) :
    letI : Algebra (Y.residueField t) (P.residueField p) :=
      ((Y.residueFieldCongr hj).inv ≫ j.residueFieldMap p).hom.toAlgebra
    IsAlgClosedIn (Y.residueField t) (P.residueField p) :=
  have h₁ : IsIso ((X.residueFieldCongr hi).inv ≫ i.residueFieldMap p) := inferInstance
  have h₂ : IsIso ((S.residueFieldCongr ht).inv ≫ g.residueFieldMap t) := inferInstance
  isAlgClosedIn_of_isIso_square h₁ h₂
    (residueFieldMap_comp_eq_of_comm w ht hx hj hi).symm h

/-- If `f ≫ g` induces an isomorphism of residue fields at `x` and `g` one at `f x`, then `f`
induces one at `x`. -/
private lemma isIso_residueFieldMap_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (h : IsIso ((f ≫ g).residueFieldMap x)) (hg : IsIso (g.residueFieldMap (f x))) :
    IsIso (f.residueFieldMap x) := by
  have h' : IsIso (g.residueFieldMap (f x) ≫ f.residueFieldMap x) := by
    rw [← Scheme.residueFieldMap_comp]
    exact h
  exact (isIso_comp_left_iff _ _).1 h'

/-- Let `p ≫ i = i' ≫ q` with `i` and `i'` closed immersions. If `p` induces an isomorphism of
residue fields at `z`, then `q` induces one at `i' z`. -/
private lemma isIso_residueFieldMap_of_comm {Z' Z X' X : Scheme.{u}} {p : Z' ⟶ Z} {i' : Z' ⟶ X'}
    {i : Z ⟶ X} {q : X' ⟶ X} (w : p ≫ i = i' ≫ q) [IsPreimmersion i] [IsPreimmersion i'] (z : Z')
    (hp : IsIso (p.residueFieldMap z)) : IsIso (q.residueFieldMap (i' z)) := by
  have h : IsIso ((i' ≫ q).residueFieldMap z) :=
    w ▸ isIso_residueFieldMap_comp p i z hp (isIso_residueFieldMap_of_isPreimmersion i _)
  have := isIso_residueFieldMap_of_isPreimmersion i' z
  have h' : IsIso (q.residueFieldMap (i' z) ≫ i'.residueFieldMap z) := by
    rw [← Scheme.residueFieldMap_comp]
    exact h
  exact (isIso_comp_right_iff _ _).1 h'

/-! ### The étale neighbourhood of the base -/

/-- Let `r` be an open immersion and let `k` have geometrically integral fibres. Over an open subset
of the image of `r ≫ k` the fibres of `r ≫ k` are geometrically irreducible. -/
private lemma geometricallyIrreducible_morphismRestrict {R Q W : Scheme.{u}} (r : R ⟶ Q)
    [IsOpenImmersion r] (k : Q ⟶ W) [GeometricallyIntegral k] (B : W.Opens)
    (hB : (B : Set W) ⊆ Set.range (r ≫ k)) : GeometricallyIrreducible ((r ≫ k) ∣_ B) := by
  have h : Surjective ((r ≫ k) ∣_ B) := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := hB y.2
    exact ⟨⟨x, show (r ≫ k) x ∈ B from hx ▸ y.2⟩,
      Subtype.ext ((morphismRestrict_base_coe (r ≫ k) B _).trans hx)⟩⟩
  have e := morphismRestrict_comp r k B
  have : Surjective (r ∣_ k ⁻¹ᵁ B ≫ k ∣_ B) := by
    rw [← e]
    exact h
  have hc : GeometricallyIrreducible (r ∣_ k ⁻¹ᵁ B ≫ k ∣_ B) := inferInstance
  rw [e]
  exact hc

/-- Let `h : V ⟶ U` be a smooth morphism of affine schemes and let `v` be a point of `V` such that
the residue field at `h v` is algebraically closed in that at `v`. There are an affine elementary
étale neighbourhood `W` of `h v` and affine open subsets `O` of `V ×[U] W` and `B` of `W` with
points over `v` and over the point of `W` such that the part of `O` over `B` has geometrically
irreducible fibres over `B`. -/
private lemma exists_isAffineOpen_geometricallyIrreducible {V U : Scheme.{u}} [IsAffine V]
    [IsAffine U] (h : V ⟶ U) [Smooth h] (v : V)
    (hv : letI : Algebra (U.residueField (h v)) (V.residueField v) :=
        ((U.residueFieldCongr rfl).inv ≫ h.residueFieldMap v).hom.toAlgebra
      IsAlgClosedIn (U.residueField (h v)) (V.residueField v)) :
    ∃ (W : EtaleNeighborhood U (h v)) (_ : W.IsElementary) (_ : IsAffine W.scheme)
      (O : (pullback h W.toBase).Opens) (q : O) (B : W.scheme.Opens),
      IsAffineOpen O ∧ IsAffineOpen B ∧ W.point ∈ B ∧ pullback.fst h W.toBase (O.ι q) = v ∧
        pullback.snd h W.toBase (O.ι q) = W.point ∧
        GeometricallyIrreducible ((O.ι ≫ pullback.snd h W.toBase) ∣_ B) := by
  obtain ⟨T, hvT, hT⟩ := exists_geometricallyIrreducible_open_fibre_of_isAlgClosedIn h v hv
  obtain ⟨W, hW, hWa, O', -, hO', hO'T⟩ := exists_etaleNeighborhood_geometricallyIntegral h (h v) T
    ⟨inferInstance, inferInstance, inferInstance⟩ h.isNormal_of_smooth
  obtain ⟨q, hqv, hqW⟩ := Scheme.Pullback.exists_preimage_pullback v W.point W.map_point.symm
  have hqO : q ∈ O' := by
    let q' := ((pullback.snd h W.toBase).fiberHomeo W.point).symm ⟨q, hqW⟩
    have hq' : (pullback.snd h W.toBase).fiberι W.point q' = q :=
      Scheme.Hom.fiberι_fiberHomeo_symm _ _ _
    rw [← hq', hO'T, hq', hqv]
    exact ⟨_, hvT, h.fiberι_asFiber v⟩
  obtain ⟨O, hO, hqO, (hOO' : O ≤ O')⟩ := exists_isAffineOpen_mem_and_subset hqO
  let m := O.ι ≫ pullback.snd h W.toBase
  have : Smooth m := inferInstance
  obtain ⟨B, hB, hWB, hBm⟩ := exists_isAffineOpen_mem_and_subset (x := W.point)
    (U := ⟨Set.range m, m.isOpenMap.isOpen_range⟩) ⟨⟨q, hqO⟩, hqW⟩
  refine ⟨W, hW, hWa, O, ⟨q, hqO⟩, B, hO, hB, hWB, hqv, hqW, ?_⟩
  have hm : (pullback h W.toBase).homOfLE hOO' ≫ O'.ι ≫ pullback.snd h W.toBase = m := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.snd h W.toBase) (Scheme.homOfLE_ι _ hOO'))
  have := geometricallyIrreducible_morphismRestrict ((pullback h W.toBase).homOfLE hOO')
    (O'.ι ≫ pullback.snd h W.toBase) B (by rwa [hm])
  rwa [hm] at this

/-- A smooth morphism `h` restricts to a smooth morphism of affine open subschemes whose source
contains a given point. -/
private lemma exists_isAffineOpen_smooth_comm {V U : Scheme.{u}} (h : V ⟶ U) [Smooth h] (v : V) :
    ∃ (V₀ : V.Opens) (U₀ : U.Opens) (h₀ : V₀.toScheme ⟶ U₀.toScheme) (v₀ : V₀),
      IsAffineOpen V₀ ∧ IsAffineOpen U₀ ∧ Smooth h₀ ∧ V₀.ι ≫ h = h₀ ≫ U₀.ι ∧ V₀.ι v₀ = v := by
  obtain ⟨U₀, hU₀, hsU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : U.Opens)) (x := h v) trivial
  obtain ⟨V₀, hV₀, hvV, (hle : V₀ ≤ h ⁻¹ᵁ U₀)⟩ :=
    exists_isAffineOpen_mem_and_subset (x := v) (U := h ⁻¹ᵁ U₀) hsU
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtTarget @Smooth := HasRingHomProperty.instIsZariskiLocalAtTarget _
  exact ⟨V₀, U₀, h.resLE U₀ V₀ hle, ⟨v, hvV⟩, hV₀, hU₀, IsZariskiLocalAtSource.resLE hle ‹_›,
    (h.resLE_comp_ι hle).symm, rfl⟩

/-- Let `h₀` lie over `h` and let `t` be a morphism to the fibre product of `h₀` and `w` whose
second component factors through `e`. Then `t` and its factor lie over `h`. -/
private lemma comp_fst_comp_eq {R V V₀ U U₀ W B : Scheme.{u}} {h : V ⟶ U} {h₀ : V₀ ⟶ U₀}
    {k : V₀ ⟶ V} {l : U₀ ⟶ U} (hw : k ≫ h = h₀ ≫ l) {w : W ⟶ U₀} {t : R ⟶ pullback h₀ w}
    {c : R ⟶ B} {e : B ⟶ W} (hc : c ≫ e = t ≫ pullback.snd h₀ w) :
    (t ≫ pullback.fst h₀ w ≫ k) ≫ h = c ≫ e ≫ w ≫ l := by
  rw [← Category.assoc c, hc]
  simp only [Category.assoc, hw, pullback.condition_assoc]

/-- Let `h : V ⟶ U` be smooth and let `v` be a point of `V` over `s` such that the residue field at
`s` is algebraically closed in that at `v`. There are an affine elementary étale neighbourhood `N`
of `s` and an affine open subscheme `P` of `V ×[U] N` with a point over `v` and over the point of
`N` such that `P` has geometrically irreducible fibres over `N`. -/
private theorem exists_etaleNeighborhood_geometricallyIrreducible {V U : Scheme.{u}} (h : V ⟶ U)
    [Smooth h] (v : V) {s : U} (hs : h v = s)
    (hv : letI : Algebra (U.residueField s) (V.residueField v) :=
        ((U.residueFieldCongr hs).inv ≫ h.residueFieldMap v).hom.toAlgebra
      IsAlgClosedIn (U.residueField s) (V.residueField v)) :
    ∃ (N : EtaleNeighborhood U s) (_ : N.IsElementary) (_ : IsAffine N.scheme) (P : Scheme.{u})
      (_ : IsAffine P) (j : P ⟶ pullback h N.toBase) (_ : IsOpenImmersion j) (p : P),
      GeometricallyIrreducible (j ≫ pullback.snd h N.toBase) ∧
        (j ≫ pullback.fst h N.toBase) p = v ∧ (j ≫ pullback.snd h N.toBase) p = N.point := by
  obtain ⟨V₀, U₀, h₀, v₀, hV₀, hU₀, _, hw, rfl⟩ := exists_isAffineOpen_smooth_comm h v
  have : IsAffine U₀ := hU₀
  have : IsAffine V₀ := hV₀
  have hu : U₀.ι (h₀ v₀) = s := (Scheme.apply_eq_of_comp_eq hw v₀).symm.trans hs
  obtain ⟨W, hW, hWa, O, q, B, hO, hB, hWB, hqv, hqW, hGI⟩ :=
    exists_isAffineOpen_geometricallyIrreducible h₀ v₀
      (isAlgClosedIn_residueField_of_comm hw hu hs rfl rfl
        (isIso_residueFieldMap_of_isPreimmersion _ _)
        (isIso_residueFieldMap_of_isPreimmersion _ _) hv)
  have : IsAffine O := hO
  let m := O.ι ≫ pullback.snd h₀ W.toBase
  let N : EtaleNeighborhood U s :=
    { scheme := B, point := ⟨W.point, hWB⟩, toBase := B.ι ≫ W.toBase ≫ U₀.ι
      map_point := (congrArg U₀.ι W.map_point).trans hu }
  have hc : (m ∣_ B) ≫ B.ι = ((m ⁻¹ᵁ B).ι ≫ O.ι) ≫ pullback.snd h₀ W.toBase := by
    rw [morphismRestrict_ι, Category.assoc]
  have H : (((m ⁻¹ᵁ B).ι ≫ O.ι) ≫ pullback.fst h₀ W.toBase ≫ V₀.ι) ≫ h = (m ∣_ B) ≫ N.toBase :=
    comp_fst_comp_eq hw hc
  refine ⟨N, N.isElementary_iff.2 (isIso_residueFieldMap_comp B.ι (W.toBase ≫ U₀.ι) _ inferInstance
    (isIso_residueFieldMap_comp W.toBase U₀.ι _ (W.isElementary_iff.1 hW) inferInstance)), hB, _,
    hB.preimage m, pullback.lift _ _ H, isOpenImmersion_pullback_lift hc H,
    ⟨q, show m q ∈ B from hqW ▸ hWB⟩, ?_, ?_, ?_⟩
  · rwa [pullback.lift_snd]
  · rw [pullback.lift_fst]
    exact congrArg V₀.ι hqv
  · rw [pullback.lift_snd]
    exact Subtype.ext ((morphismRestrict_base_coe m B _).trans hqW)

/-! ### Étale base change of a one-step dévissage -/

section Etale

variable {X S X' Y' Z' : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {F' : X'.Modules}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] [F'.IsQuasicoherent]
  [F'.IsFiniteType]
  {q : X' ⟶ X} {x' : X'} (E : OneStepDevissageAt f F (q x'))
  {u : Y' ⟶ E.toOneStepDevissage.Y} {p : Z' ⟶ E.toOneStepDevissage.Z} {i : Z' ⟶ X'} {π : Z' ⟶ Y'}
  (hX : IsPullback p i E.toOneStepDevissage.i q) (hY : IsPullback p π E.toOneStepDevissage.π u)
  {z' : Z'} (hz : i z' = x')

include hX hz in
/-- The point of the closed subscheme over `x'` lies over the distinguished point. -/
private lemma OneStepDevissageAt.apply_eq_z : p z' = E.z :=
  E.toOneStepDevissage.i.injective <| by rw [Scheme.apply_eq_of_comp_eq hX.w, hz, E.i_z]

include hX hY hz in
/-- The point of the smooth scheme under the point over `x'` lies over the distinguished point. -/
private lemma OneStepDevissageAt.apply_eq_y : u (π z') = E.y := by
  rw [← Scheme.apply_eq_of_comp_eq hY.w, E.apply_eq_z hX hz, E.π_z]

include hX hY hz in
/-- The fibre of the finite morphism through the point over `x'` is that point. -/
private lemma OneStepDevissageAt.preimage_eq_singleton (hu : IsIso (u.residueFieldMap (π z'))) :
    π ⁻¹' {π z'} = {z'} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun w hw ↦
    eq_of_isPullback_of_isIso_residueFieldMap hY ?_ hw hu⟩
  have h : p w ∈ E.toOneStepDevissage.π ⁻¹' {E.y} :=
    (Scheme.apply_eq_of_comp_eq hY.w w).trans ((congrArg u hw).trans (E.apply_eq_y hX hY hz))
  rw [E.fiber_eq_singleton] at h
  exact h.trans (E.apply_eq_z hX hz).symm

omit [F'.IsQuasicoherent] in
include E in
/-- The support of an étale inverse image on the fibre through `x'` has the dimension of the support
on the fibre through the image of `x'`, and has it at `x'`. -/
private lemma OneStepDevissageAt.exists_dimension_of_etale [Etale q]
    (e : (Scheme.Modules.pullback q).obj F ≅ F') :
    ∃ h : (q ≫ f).asFiber x' ∈
        SheafOfModules.supp ((Scheme.Modules.pullback ((q ≫ f).fiberι ((q ≫ f) x'))).obj F'),
      topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback ((q ≫ f).fiberι ((q ≫ f) x'))).obj F')) =
        topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (q x')))).obj F)) ∧
      topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback ((q ≫ f).fiberι ((q ≫ f) x'))).obj F'))
          ⟨(q ≫ f).asFiber x', h⟩ =
        topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback ((q ≫ f).fiberι ((q ≫ f) x'))).obj F')) :=
  exists_mem_supp_fiber_dimension_of_etale q f F F'
    (by rw [← SheafOfModules.supp_eq_of_iso e, DCAG.Modules.supp_pullback]) x' E.mem_fiber_support
    E.dimension

variable [Etale q] [Etale u] [IsAffine X'] [IsAffine Y']
  [GeometricallyIrreducible (u ≫ E.toOneStepDevissage.g)]

/-- Let `q : X' ⟶ X` and `u : Y' ⟶ Y` be étale with `X'` and `Y'` affine and with the same base
change `Z'` to `Z`, and let the fibres of `Y'` over `S` be geometrically irreducible. This is the
one-step dévissage of the inverse image of `F` on `X'` over `S` with closed subscheme `Z'` and
smooth scheme `Y'`. -/
private def OneStepDevissageAt.etaleBaseChangeOneStep (e : (Scheme.Modules.pullback q).obj F ≅ F') :
    OneStepDevissage (q ≫ f) F' ((q ≫ f) x') where
  Z := Z'
  Y := Y'
  i := i
  π := π
  g := u ≫ E.toOneStepDevissage.g
  G := (Scheme.Modules.pullback p).obj E.toOneStepDevissage.G
  quasi_coherent_G := inferInstance
  finite_type_G := SheafOfModules.pullback_isFiniteType p.toLRSHom.toShHom _
  over_base := by rw [← hX.w_assoc, E.toOneStepDevissage.over_base, hY.w_assoc]
  affine_X := inferInstance
  affine_S := E.toOneStepDevissage.affine_S
  affine_Z :=
    have : IsFinite π := MorphismProperty.of_isPullback hY E.toOneStepDevissage.finite
    isAffine_of_isAffineHom π
  affine_Y := inferInstance
  closed_immersion := MorphismProperty.of_isPullback hX E.toOneStepDevissage.closed_immersion
  finite_presentation := E.toOneStepDevissage.finite_presentation.imp
    (MorphismProperty.of_isPullback hX) (.imp (MorphismProperty.of_isPullback hX)
      (MorphismProperty.of_isPullback hX))
  module_iso :=
    have := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hX
      E.toOneStepDevissage.G
    e.symm ≪≫ (Scheme.Modules.pullback q).mapIso E.toOneStepDevissage.module_iso ≪≫
      asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hX.w).app
        E.toOneStepDevissage.G)
  finite := MorphismProperty.of_isPullback hY E.toOneStepDevissage.finite
  smooth := inferInstance
  geometrically_irreducible := inferInstance
  fiber_dimension t := (topologicalKrullDim_fiber_comp_eq_of_etale u E.toOneStepDevissage.g t).trans
    ((E.toOneStepDevissage.fiber_dimension t).trans (E.exists_dimension_of_etale e).snd.1.symm)

/-- The one-step dévissage of the inverse image of `F` on `X'` is one at a point `x'` of `X'` that
is the image of a point of `Z'` at whose image `u` induces an isomorphism of residue fields. -/
private def OneStepDevissageAt.etaleBaseChange (e : (Scheme.Modules.pullback q).obj F ≅ F')
    (hu : IsIso (u.residueFieldMap (π z'))) : OneStepDevissageAt (q ≫ f) F' x' where
  toOneStepDevissage := E.etaleBaseChangeOneStep hX hY e
  mem_fiber_support := (E.exists_dimension_of_etale e).fst
  dimension := (E.exists_dimension_of_etale e).snd.2
  z := z'
  y := π z'
  i_z := hz
  π_z := rfl
  g_y := (congrArg E.toOneStepDevissage.g (E.apply_eq_y hX hY hz)).trans E.g_y
  fiber_eq_singleton := E.preimage_eq_singleton hX hY hz hu
  residueField_purelyTranscendental :=
    purelyTranscendental_residueField_of_comm (g := 𝟙 S) (Category.comp_id _).symm rfl E.g_y _
      (E.apply_eq_y hX hY hz) inferInstance hu E.residueField_purelyTranscendental

end Etale

/-! ### Dévissages over an étale base change -/

variable {X S S' P : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType] {r : S' ⟶ S} [IsAffine S']

/-- Let `r : S' ⟶ S` be a morphism with `S'` affine and let `x'` be a point of `X ×[S] S'` over `x`
at whose image in `S'` the morphism `r` induces an isomorphism of residue fields. The base change of
a one-step dévissage at `x` is a one-step dévissage at `x'`. -/
private lemma OneStepDevissageAt.exists_isPullback {x : X} (D : OneStepDevissageAt f F x)
    {x' : ↥(pullback f r)} (hx : pullback.fst f r x' = x)
    (hr : IsIso (r.residueFieldMap (pullback.snd f r x')))
    [((Scheme.Modules.pullback (pullback.fst f r)).obj F).IsFiniteType] :
    ∃ (E : OneStepDevissageAt (pullback.snd f r)
        ((Scheme.Modules.pullback (pullback.fst f r)).obj F) x')
      (pY : E.toOneStepDevissage.Y ⟶ D.toOneStepDevissage.Y)
      (pZ : E.toOneStepDevissage.Z ⟶ D.toOneStepDevissage.Z),
      IsPullback pY E.toOneStepDevissage.g D.toOneStepDevissage.g r ∧
        IsPullback pZ E.toOneStepDevissage.i D.toOneStepDevissage.i (pullback.fst f r) ∧
        IsPullback pZ E.toOneStepDevissage.π D.toOneStepDevissage.π pY ∧
        E.toOneStepDevissage.G = (Scheme.Modules.pullback pZ).obj D.toOneStepDevissage.G := by
  have hs : r (pullback.snd f r x') = f x := by
    rw [← Scheme.apply_eq_of_comp_eq pullback.condition, hx]
  obtain ⟨_, _, _, E₀, pY, pZ, hY, hZX, hZY, hG⟩ :=
    OneStepDevissage.baseChange f F (f x) (pullback.snd f r x') r hs D.toOneStepDevissage
  obtain ⟨y', hy, hys⟩ := Scheme.exists_preimage_of_isPullback hY D.y _ (D.g_y.trans hs.symm)
  obtain ⟨z', hz, hzy⟩ := Scheme.exists_preimage_of_isPullback hZY D.z y' (D.π_z.trans hy.symm)
  obtain ⟨E, hE, -, -⟩ := D.exists_of_isPullback (.of_hasPullback f r) (.refl _) hx hs hr E₀ hY hZX
    hZY hz ((congrArg E₀.g hzy).trans hys) hy hys
  obtain rfl := eq_of_heq hE
  exact ⟨E, pY, pZ, hY, hZX, hZY, hG⟩

/-- Let `r : S' ⟶ S` and `v : P ⟶ Y` be étale with `S'` and `P` affine and let `P ⟶ S'` be a
morphism over `S`. There is an affine scheme `X'` étale over `X ×[S] S'` that has the base change
`Z ×[Y] P` to `Z`. -/
private lemma OneStepDevissage.exists_etale_isPullback [Etale r] {s : S}
    (D : OneStepDevissage f F s)
    [IsAffine P] {v : P ⟶ D.Y} [Etale v] {c : P ⟶ S'} (w : v ≫ D.g = c ≫ r) :
    ∃ (X' : Scheme.{u}) (_ : IsAffine X') (q : X' ⟶ pullback f r) (_ : Etale q)
      (i : pullback D.π v ⟶ X'), IsPullback (pullback.fst D.π v) i D.i (q ≫ pullback.fst f r) ∧
        i ≫ q ≫ pullback.snd f r = pullback.snd D.π v ≫ c := by
  have := D.affine_X
  have := D.affine_S
  have hc : (pullback.fst D.π v ≫ D.i) ≫ f = (pullback.snd D.π v ≫ c) ≫ r := by
    rw [Category.assoc, D.over_base, pullback.condition_assoc, w, Category.assoc]
  have hl : pullback.fst D.π v ≫ D.i = pullback.lift _ _ hc ≫ pullback.fst f r :=
    (pullback.lift_fst _ _ hc).symm
  have : Etale (pullback.lift _ _ hl) := etale_of_comp_eq _ _ (pullback.lift_fst _ _ hl)
  obtain ⟨X', q, hX', hq, e, he⟩ := DCAG.Etale.exists_etale_lift_of_isClosedImmersion
    (pullback.snd D.i (pullback.fst f r)) (pullback.lift _ _ hl)
  have H : IsPullback (pullback.lift _ _ hl) (e.hom ≫ pullback.snd _ q)
      (pullback.snd D.i (pullback.fst f r)) q :=
    .of_iso_pullback ⟨by rw [← he, Category.assoc, pullback.condition, Category.assoc]⟩ e he rfl
  refine ⟨X', hX', q, hq, e.hom ≫ pullback.snd _ q, ?_, ?_⟩
  · have := H.paste_horiz (.of_hasPullback D.i (pullback.fst f r))
    rwa [pullback.lift_fst] at this
  · rw [← H.w_assoc, pullback.lift_snd_assoc, pullback.lift_snd]

/-- The étale scheme over `X ×[S] S'` with the base change `Z ×[Y] P` to `Z` has, for a point `p` of
`P` over the distinguished point of `Y`, a point in the image of `Z ×[Y] P` over `x` and `p`. -/
private lemma OneStepDevissageAt.exists_etale_isPullback [Etale r] {x : X}
    (D : OneStepDevissageAt f F x) [IsAffine P] {v : P ⟶ D.toOneStepDevissage.Y} [Etale v]
    {c : P ⟶ S'} (w : v ≫ D.toOneStepDevissage.g = c ≫ r) {p : P} (hp : v p = D.y) :
    ∃ (X' : Scheme.{u}) (_ : IsAffine X') (q : X' ⟶ pullback f r) (_ : Etale q)
      (i : pullback D.toOneStepDevissage.π v ⟶ X') (z' : ↥(pullback D.toOneStepDevissage.π v)),
      IsPullback (pullback.fst D.toOneStepDevissage.π v) i D.toOneStepDevissage.i
          (q ≫ pullback.fst f r) ∧
        i ≫ q ≫ pullback.snd f r = pullback.snd D.toOneStepDevissage.π v ≫ c ∧
        pullback.fst D.toOneStepDevissage.π v z' = D.z ∧
        pullback.snd D.toOneStepDevissage.π v z' = p ∧
        (q ≫ pullback.fst f r) (i z') = x ∧ (q ≫ pullback.snd f r) (i z') = c p := by
  obtain ⟨X', hX', q, hq, i, hX, hb⟩ := D.toOneStepDevissage.exists_etale_isPullback w
  obtain ⟨z', hz, hzp⟩ := Scheme.Pullback.exists_preimage_pullback D.z p
    (f := D.toOneStepDevissage.π) (g := v) (D.π_z.trans hp.symm)
  exact ⟨X', hX', q, hq, i, z', hX, hb, hz, hzp,
    (Scheme.apply_eq_of_comp_eq hX.w z').symm.trans (by rw [hz, D.i_z]),
    (Scheme.apply_eq_of_comp_eq hb z').trans (congrArg c hzp)⟩

/-- Let `ZE ⟶ YE` be the base change of `ZD ⟶ YD` along `YE ⟶ YD`, itself a base change over `S`.
A square over `ZE ⟶ YE` that commutes over the base is cartesian if it is so over `ZD ⟶ YD`. -/
private lemma isPullback_of_comp {C : Type*} [Category* C] {Z' ZE ZD Q YE YD B' B : C}
    {pZ : ZE ⟶ ZD} {πE : ZE ⟶ YE} {πD : ZD ⟶ YD} {pY : YE ⟶ YD} {g : YE ⟶ B'} {gD : YD ⟶ B}
    {b : B' ⟶ B} (hEY : IsPullback pY g gD b) (hEZ : IsPullback pZ πE πD pY) {t : Z' ⟶ ZE}
    {π : Z' ⟶ Q} {l : Q ⟶ YE} (h : IsPullback (t ≫ pZ) π πD (l ≫ pY))
    (hg : t ≫ πE ≫ g = π ≫ l ≫ g) : IsPullback t π πE l :=
  .of_right h (hEY.hom_ext (by simpa only [Category.assoc, hEZ.w] using h.w)
    (by simpa only [Category.assoc] using hg)) hEZ

/-- Let `r : S' ⟶ S` be étale, let `q : X' ⟶ X ×[S] S'` and `v : P ⟶ Y` be étale with the same base
change `Z'` to `Z`, and let `P` be over `S'` with geometrically irreducible fibres, all schemes
affine. At a point of `X'` that is the image of a point of `Z'` over `z` with the residue fields of
`S` and `Y`, the inverse image of `F` on `X'` has a one-step dévissage over `S'` with closed
subscheme `Z'` and smooth scheme `P`. -/
private lemma OneStepDevissageAt.exists_of_etale [Etale r] {x : X} (D : OneStepDevissageAt f F x)
    [IsAffine P] {v : P ⟶ D.toOneStepDevissage.Y} [Etale v] {c : P ⟶ S'}
    [GeometricallyIrreducible c]
    (w : v ≫ D.toOneStepDevissage.g = c ≫ r) {X' Z' : Scheme.{u}} [IsAffine X']
    {q : X' ⟶ pullback f r} [Etale q] {p : Z' ⟶ D.toOneStepDevissage.Z} {i : Z' ⟶ X'} {π : Z' ⟶ P}
    (hX : IsPullback p i D.toOneStepDevissage.i (q ≫ pullback.fst f r))
    (hπ : IsPullback p π D.toOneStepDevissage.π v) (hb : i ≫ q ≫ pullback.snd f r = π ≫ c) {z' : Z'}
    (hz : p z' = D.z) (hr : IsIso (r.residueFieldMap ((q ≫ pullback.snd f r) (i z'))))
    (hv : IsIso (v.residueFieldMap (π z')))
    [((Scheme.Modules.pullback (q ≫ pullback.fst f r)).obj F).IsFiniteType] :
    ∃ (D' : OneStepDevissageAt (q ≫ pullback.snd f r)
        ((Scheme.Modules.pullback (q ≫ pullback.fst f r)).obj F) (i z'))
      (e : D'.toOneStepDevissage.Y ⟶ P) (p' : D'.toOneStepDevissage.Z ⟶ D.toOneStepDevissage.Z),
      IsIso e ∧ D'.toOneStepDevissage.g = e ≫ c ∧ e D'.y = π z' ∧ p' D'.z = D.z ∧
        IsPullback p' D'.toOneStepDevissage.i D.toOneStepDevissage.i (q ≫ pullback.fst f r) ∧
        IsPullback p' D'.toOneStepDevissage.π D.toOneStepDevissage.π (e ≫ v) ∧
        Nonempty (D'.toOneStepDevissage.G ≅
          (Scheme.Modules.pullback p').obj D.toOneStepDevissage.G) := by
  have : ((Scheme.Modules.pullback (pullback.fst f r)).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (pullback.fst f r).toLRSHom.toShHom F
  have hx : pullback.fst f r (q (i z')) = x :=
    (Scheme.apply_eq_of_comp_eq hX.w z').symm.trans (by rw [hz, D.i_z])
  obtain ⟨E, pY, pZ, hEY, hEX, hEZ, hG⟩ := D.exists_isPullback hx hr
  have hu := hEY.lift_fst v c w
  have hc := hEY.lift_snd v c w
  have : Etale pY := MorphismProperty.of_isPullback hEY.flip ‹Etale r›
  have : Etale (hEY.lift v c w) := etale_of_comp_eq _ pY hu
  have : GeometricallyIrreducible (hEY.lift v c w ≫ E.toOneStepDevissage.g) := by rwa [hc]
  have hX' := hX.of_right' hEX
  have hp := hEX.lift_fst p (i ≫ q) (by rw [hX.w, Category.assoc])
  have hp' := hEX.lift_snd p (i ≫ q) (by rw [hX.w, Category.assoc])
  have hπ' : IsPullback (hEX.lift p (i ≫ q) (by rw [hX.w, Category.assoc])) π
      E.toOneStepDevissage.π (hEY.lift v c w) := isPullback_of_comp hEY hEZ (by rwa [hp, hu]) <| by
    rw [← E.toOneStepDevissage.over_base, hc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hp').trans ((Category.assoc _ _ _).trans hb))
  have hres : IsIso ((hEY.lift v c w).residueFieldMap (π z')) :=
    isIso_residueFieldMap_of_comp _ pY _ (by rwa [hu]) <|
      isIso_residueFieldMap_of_isPullback hEY _ <|
      (r.isIso_residueFieldMap_congr ((Scheme.apply_eq_of_comp_eq hb z').trans
        (congr($hc (π z'))).symm)).1 hr
  exact ⟨E.etaleBaseChange hX' hπ' rfl ((Scheme.Modules.pullbackComp q (pullback.fst f r)).app F)
    hres,
    𝟙 P, p, (inferInstance : IsIso (𝟙 P)), hc.trans (Category.id_comp c).symm, rfl, hz, hX,
    (Category.id_comp v).symm ▸ hπ,
    ⟨(Scheme.Modules.pullback _).mapIso (eqToIso hG) ≪≫
      (Scheme.Modules.pullbackComp _ pZ).app D.toOneStepDevissage.G ≪≫
      (Scheme.Modules.pullbackCongr hp).app D.toOneStepDevissage.G⟩⟩

/-! ### Dévissages and elementary étale neighbourhoods -/

/-- Let `V` and `U` be elementary étale neighbourhoods of `(Y, y)` and `(S, s)` with a morphism
`V ⟶ U`, where `Y` is the smooth scheme of a one-step dévissage. The residue field at the point of
`U` is algebraically closed in that at the point of `V`. -/
private lemma OneStepDevissageAt.isAlgClosedIn_residueField {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissageAt f F x) {U : EtaleNeighborhood S (f x)} (hU : U.IsElementary)
    {V : EtaleNeighborhood D.toOneStepDevissage.Y D.y} (hV : V.IsElementary)
    {h : V.scheme ⟶ U.scheme} (hc : V.toBase ≫ D.toOneStepDevissage.g = h ≫ U.toBase)
    (hp : h V.point = U.point) :
    letI : Algebra (U.scheme.residueField U.point) (V.scheme.residueField V.point) :=
      ((U.scheme.residueFieldCongr hp).inv ≫ h.residueFieldMap V.point).hom.toAlgebra
    IsAlgClosedIn (U.scheme.residueField U.point) (V.scheme.residueField V.point) :=
  let : Algebra (S.residueField (f x)) (D.toOneStepDevissage.Y.residueField D.y) :=
    ((S.residueFieldCongr D.g_y).inv ≫ D.toOneStepDevissage.g.residueFieldMap D.y).hom.toAlgebra
  have := D.residueField_purelyTranscendental
  isAlgClosedIn_residueField_of_comm hc U.map_point D.g_y hp V.map_point (U.isElementary_iff.1 hU)
    (V.isElementary_iff.1 hV) (IsAlgClosedIn.of_purelyTranscendental _ _)

/-- Let `j` be an open immersion to `V ×[U] N`. If `N ⟶ U` and `e : V ⟶ Y` induce isomorphisms of
residue fields at the images of a point `p`, then so does the composite to `Y` at `p`. -/
private lemma isIso_residueFieldMap_comp_fst_comp {P V U N Y : Scheme.{u}} {h : V ⟶ U} {n : N ⟶ U}
    (j : P ⟶ pullback h n) [IsOpenImmersion j] (e : V ⟶ Y) {p : P} {a : V} {b : N}
    (ha : (j ≫ pullback.fst h n) p = a) (hb : (j ≫ pullback.snd h n) p = b)
    (he : IsIso (e.residueFieldMap a)) (hn : IsIso (n.residueFieldMap b)) :
    IsIso ((j ≫ pullback.fst h n ≫ e).residueFieldMap p) :=
  isIso_residueFieldMap_comp j _ p inferInstance <| isIso_residueFieldMap_comp _ e _
    (isIso_residueFieldMap_pullback_fst_of_right h n _ ((n.isIso_residueFieldMap_congr hb).2 hn))
    ((e.isIso_residueFieldMap_congr ha).2 he)

/-- Let a one-step dévissage of `F/X/S` at `x` with smooth scheme `Y` and elementary étale
neighbourhoods `V` of `(Y, y)` and `U` of `(S, s)` with a morphism `V ⟶ U` be given. There are
elementary étale neighbourhoods `W` of `U` and `A` of `(X, x)`, with a morphism `A ⟶ W`, and a
one-step dévissage of the inverse image of `F` on `A` over `W` at the point of `A` such that its
smooth scheme is an open subscheme of `V ×[U] W`, its closed subscheme is the base change of `Z` and
its module is the inverse image of `G`. -/
@[stacks 05HE]
theorem exists_oneStepDevissageAt_of_etaleNeighborhood
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissageAt f F x)
    (U : EtaleNeighborhood S (f x)) (hU : U.IsElementary)
    (V : EtaleNeighborhood D.toOneStepDevissage.Y D.y)
    (hV : V.IsElementary) (h : V.scheme ⟶ U.scheme)
    (hcomm : V.toBase ≫ D.toOneStepDevissage.g = h ≫ U.toBase)
    (hpoint : h V.point = U.point) :
    ∃ (W : EtaleNeighborhood U.scheme U.point)
      (_ : W.IsElementary)
      (A : EtaleNeighborhood X x) (_ : A.IsElementary)
      (b : A.scheme ⟶ W.scheme),
      b A.point = W.point ∧
      A.toBase ≫ f = b ≫ W.toBase ≫ U.toBase ∧
      ∃ (hl : LocallyOfFiniteType b)
        (hq : ((Scheme.Modules.pullback A.toBase).obj F).IsQuasicoherent)
        (ht : ((Scheme.Modules.pullback A.toBase).obj F).IsFiniteType),
        letI := hl
        letI := hq
        letI := ht
        ∃ (D' : OneStepDevissageAt b ((Scheme.Modules.pullback A.toBase).obj F) A.point)
          (j : D'.toOneStepDevissage.Y ⟶ pullback h W.toBase)
          (p : D'.toOneStepDevissage.Z ⟶ D.toOneStepDevissage.Z),
          IsOpenImmersion j ∧
          D'.toOneStepDevissage.g = j ≫ pullback.snd h W.toBase ∧
          (j ≫ pullback.fst h W.toBase) D'.y = V.point ∧
          p D'.z = D.z ∧
          D'.toOneStepDevissage.i ≫ A.toBase =
            p ≫ D.toOneStepDevissage.i ∧
          IsPullback p D'.toOneStepDevissage.i D.toOneStepDevissage.i
            A.toBase ∧
          IsPullback p D'.toOneStepDevissage.π D.toOneStepDevissage.π
            (j ≫ pullback.fst h W.toBase ≫ V.toBase) ∧
          Nonempty (D'.toOneStepDevissage.G ≅
            (Scheme.Modules.pullback p).obj D.toOneStepDevissage.G) := by
  have := smooth_of_etale_square V.toBase D.toOneStepDevissage.g U.toBase h hcomm
  obtain ⟨N, hN, hNa, P, hP, j, hj, p, hGI, hpV, hpN⟩ :=
    exists_etaleNeighborhood_geometricallyIrreducible h V.point hpoint
      (D.isAlgClosedIn_residueField hU hV hcomm hpoint)
  let v : P ⟶ D.toOneStepDevissage.Y := j ≫ pullback.fst h N.toBase ≫ V.toBase
  have w : v ≫ D.toOneStepDevissage.g = (j ≫ pullback.snd h N.toBase) ≫ N.toBase ≫ U.toBase := by
    simp only [v, Category.assoc, hcomm, pullback.condition_assoc]
  obtain ⟨X', hX', q, hq, i, z', hX, hb, hz, hzp, hx, hs⟩ :=
    D.exists_etale_isPullback w (p := p) ((congrArg V.toBase hpV).trans V.map_point)
  rw [hpN] at hs
  have hv : IsIso (v.residueFieldMap (pullback.snd D.toOneStepDevissage.π v z')) :=
    (v.isIso_residueFieldMap_congr hzp).2 <|
      isIso_residueFieldMap_comp_fst_comp j V.toBase hpV hpN (V.isElementary_iff.1 hV)
        (N.isElementary_iff.1 hN)
  let A : EtaleNeighborhood X x := ⟨X', i z', q ≫ pullback.fst f (N.toBase ≫ U.toBase), hx⟩
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hX
    D.toOneStepDevissage.closed_immersion
  have hA : A.IsElementary := A.isElementary_iff.2 <| isIso_residueFieldMap_of_comm hX.w z' <|
    isIso_residueFieldMap_of_isPullback (.of_hasPullback D.toOneStepDevissage.π v) z' hv
  have hF := SheafOfModules.pullback_isFiniteType A.toBase.toLRSHom.toShHom F
  obtain ⟨D', e, p', he, hg, hy, hz', hi, hπ, hG⟩ :=
    D.exists_of_etale w hX (.of_hasPullback _ _) hb hz
    (((N.toBase ≫ U.toBase).isIso_residueFieldMap_congr hs).2
      ((U.comp N).isElementary_iff.1 (hU.comp hN))) hv
  refine ⟨N, hN, A, hA, q ≫ pullback.snd f _, hs, ?_, inferInstance, inferInstance, hF, D', e ≫ j,
    p', inferInstance, by rw [hg, Category.assoc],
    (congrArg (j ≫ pullback.fst h N.toBase) (hy.trans hzp)).trans hpV, hz', hi.w.symm, hi,
    by rwa [Category.assoc], hG⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry

end
