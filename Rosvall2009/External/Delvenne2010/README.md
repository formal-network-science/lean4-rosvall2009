# Delvenne, Yaliraki, Barahona: modularity after one step

## Source

J.-C. Delvenne, S. N. Yaliraki, M. Barahona, *Stability of graph communities across time scales*,
Proceedings of the National Academy of Sciences 107 (2010), 12755-12760,
<https://doi.org/10.1073/pnas.0903215107>, arXiv:0812.1811, the version that the paper cites.

## Statement

`External.Delvenne2010.autocovariance_one_eq`: on an undirected network, the autocovariance of the
stationary random walk at time one, clustered by a partition, is the modularity of the partition.

## Proof

From the definitions, as the source says: with the stationary distribution `π_α = d_α / 2m` and the transition probabilities
`A_αβ / d_α`, each term `π_α M_αβ - π_α π_β` of the autocovariance is `(A_αβ - d_α d_β / 2m) / 2m`.

## Use in the paper

Section 4 describes modularity as a one-step measure of movement on a network
(`Rosvall2009.modularity_eq_one_step`).
