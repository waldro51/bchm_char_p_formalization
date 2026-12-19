module

public import BCHM.Session1.AmpleTwist
public import BCHM.Session1.FullExtension
public import BCHM.Session1.StableDifference
import BCHM.Session1.ProjectiveAmple

/-! Symmetric intersection forms on a normal projective variety. The
normalization is the factorial times the leading coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {n : ℕ}

theorem volume_grid (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n) :
    Polar.Grid (IntegralAmple π) (volume n) n := by
  refine ⟨fun a b => IntegralAmple.add,?_,fun E hE => positive_grid hx hp hu hπ hd E hE⟩
  intro A B ha hb
  filter_upwards [ample_twists hx hu ha (cartier_neg hb.1)] with m hm
  rwa [sub_eq_add_neg,add_comm]

theorem intersection_data (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n) :
    ∃ f : (Fin n → Divisor X) → ℝ,
      (∀ A, ∀ e : Equiv.Perm (Fin n), f (A ∘ e) = f A) ∧
      (∀ i, Polar.LinearAt f i) ∧
      ∀ H, IntegralAmple π H →
        Tendsto (fun m : ℕ => (n.factorial : ℝ) * Module.finrank k (sections H m) / (m : ℝ)^n)
          atTop (𝓝 (f (fun _ => H))) := by
  have g := volume_grid hx hp hu hπ hd
  obtain ⟨A,hA,_⟩ := effectiveAmple hx hπ
  have ha : IntegralAmple π A := ⟨hA.1,ampleOfCartier hA⟩
  obtain ⟨f,hf,hl,hs⟩ := Polar.extend_symmetric g.add (fun _ h => h.1)
    (g.additive ha) (Polar.Grid.symmetric (volume n) A)
  refine ⟨f,hs,hl,fun H h => ?_⟩
  rw [hf _ (fun _ => h),g.diagonal ha h]
  simpa only [mul_div_assoc] using
    ((volume_spec hx hu hπ hd h).2.const_mul (n.factorial : ℝ))

lemma diff_on {E : Type*} [AddCommGroup E] {S : E → Prop} {f g : E → ℝ}
    (h : ∀ y, S y → f y = g y) (ha : ∀ x y, S x → S y → S (x+y))
    (D : Fin n → E) (hd : ∀ i, S (D i)) {x : E} (hx : S x) :
    Polar.diff f D x = Polar.diff g D x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih =>
    rw [Polar.diff,Polar.diff,ih _ (fun j => hd j.succ) (ha _ _ hx (hd 0)),
      ih _ (fun j => hd j.succ) hx]

theorem intersection_nonnegative (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (f : (Fin n → Divisor X) → ℝ) (hs : ∀ A, ∀ e : Equiv.Perm (Fin n), f (A ∘ e) = f A)
    (hl : Polar.Separate (IntegralAmple π) f)
    (hg : ∀ H, IntegralAmple π H →
      Tendsto (fun m : ℕ => (n.factorial : ℝ) * Module.finrank k (sections H m) / (m : ℝ)^n)
        atTop (𝓝 (f (fun _ => H)))) (D : Fin n → Divisor X) (hD : ∀ i, IntegralAmple π (D i)) :
    0 ≤ f D := by
  have g := volume_grid hx hp hu hπ hd
  obtain ⟨A,hA,_⟩ := effectiveAmple hx hπ
  have ha : IntegralAmple π A := ⟨hA.1,ampleOfCartier hA⟩
  have he (H : Divisor X) (h : IntegralAmple π H) :
      f (fun _ => H) = (n.factorial : ℝ) * volume n H :=
    tendsto_nhds_unique (hg H h) (by simpa only [mul_div_assoc] using
      ((volume_spec hx hu hπ hd h).2.const_mul (n.factorial : ℝ)))
  obtain ⟨m,hm,he'⟩ := ((eventually_gt_atTop (0 : ℕ)).and (g.shift ha ha hD)).exists
  have e := diff_on (f := fun H => f (fun _ => H)) (g := fun H => (n.factorial : ℝ)*volume n H)
    he g.add D hD (ha.multiple hm)
  rw [Polar.diff_diagonal g.add hl hD (ha.multiple hm),Polar.symSum_eq (hs D),
    Polar.diff_mul] at e
  have hpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (mul_left_cancel₀ hpos.ne' e).symm ▸ he'.1

end BCHM.Session1
end
