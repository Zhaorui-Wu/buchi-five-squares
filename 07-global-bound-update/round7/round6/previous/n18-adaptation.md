# Scaling the common-curve argument to the length-18 contact certificate

This note applies **projected-curve.md** using the separate length-18 contact and scaled support hypotheses. Keep $R=2^{1104}$, $p>k\ge R^{14}$ and the enlarged $R^{32}$ bound for ordinary relations.

Take $n=18$, $P=p^{17}$, $2^{45}\le A\le 2^{300}$, and
\[
\Gamma=\lceil (2+70/51)A\rceil,\quad
\Delta_0=\lceil A/2^{40}\rceil,\quad
\Delta_1=\lceil24965A/10^9\rceil,\quad
m_*=\lceil734A/10^9\rceil,\quad
e_0=3708157940256,\quad e_1=135092.
\]
Assume the first null space contains the required derivatives through order $(68\Delta_0+\Delta_1+2+m_*)P$. Assume also the ordinary $B_0$ of degree $<R$ has its scaled representation through order $(68\Delta_0+\Delta_1+2)P$ with multipliers of degree $\le RP$.

In §2 remove only the 17 positive slots of the second vector, using the scaled support argument with step $\Delta_0$ at each removal. This costs $34\Delta_0$ and needs $16!\,e_0^{17}<R^2<p$. The final supported-power step uses $\Delta_1$ and the extraction of the second base residue costs 1. The new conservative degree and multiplier parameter is
\[
 e=56\Gamma\,17!\,e_1^{17}+34\Delta_0+\Delta_1+1.
\]
Take the ordinary Hasse derivative in $v$ of any order $l\le m_*$. The total through §2 is now $34\Delta_0+\Delta_1+1+l$.

In §3 the remaining positive slots have length 17. Use the **unscaled** support inputs there, taking vertical derivatives through weight $33P$. The new prefactor bounding $\deg g/(P/p)$ is $19e\,16!(e+1)^{16}<2^{11025}<R^{10}<p$. In §§4–5 there are 17 deformation variables and $s_0=20$. The final contraction bound in raw weights becomes
\[
 P(22e\,17!(e+1)^{17}+R)<2^{11675}P<R^{11}P.
\]
Both integer inequalities follow by substituting $e\le56\lceil 172\cdot2^{300}/51\rceil17!\,135092^{17}+2^{300}$. The $R^{11}$ bound in §5 replaces $R^9$. In §6 the resulting ordinary relation and multiplier bounds are each below $R^{13}$ in normalized units by $a\le R$ and $e<R$. In particular $R^{13}<k/2$.

After §2 the vertical removal, the truncated base action, the low coefficients in the deformation and the last residue extraction cost at most $33+1+1+1=36$ in normalized derivative order. This fits in $34\Delta_0+1$ because $\Delta_0\ge32$. The old $B_0$ terms independently need just one more unit above their own derivative budget, also allowed because $m_*\ge1$. Thus $(m_*+1)\deg C\le e$.

Since $\Gamma\le337255 A/10^5$ and $34\Delta_0+\Delta_1+1\le A$, a valid cutoff is
\[
 D'=\left\lfloor\frac{56\cdot337255\cdot10^4\cdot17!\cdot135092^{17}+10^9}{734}\right\rfloor<2^{367}.
\]
This is the degree input to the shared moment test, not an upper bound on the integral root itself.
