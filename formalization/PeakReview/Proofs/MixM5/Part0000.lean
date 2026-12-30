module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 5, leaves 1 through 21928 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 5

theorem part_llllll : start.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x738e70d9b1b361ad839c6c6b4d86cd8d66d10d9b1ad631b398d6b0e9ad20d9b1b3635a3661b339399b321b36399cc6b4366c6ce1b36359b440f1d2acd9c55d2a0f9c2bb36146d362ad66b454d9c55b362a1366c69d326b4b46cd8e935b1ad1d3a435a5b21d3a1d7315d8a366c55d2a6b362ad6c542366c6d38d1a6cd8d66c730e669cce641b33534d99a9a1d2d956ce2a6b5506ece14e3556ce2a6d426cd8d69c366c6cc6cd8d66c4356b4ea0d66ea0d56aad43b3615d29d29b362ad553510
  decide +kernel

theorem part_lllllrll : start.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ae664e8cf36ae8370d68d55b0d5156cd2d559ad334b46c6cc6a6cd88ea8ea987aa552ab752aa56a551d2749b32b54d48
  decide +kernel

theorem part_lllllrlrll : start.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b53634db1b0b566ad466b9568c4da9a65aaaa35366725ca9cd8d8da70b59a51ad50
  decide +kernel

theorem part_lllllrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e52ec9ad0
  decide +kernel

theorem part_lllllrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f43c6cdb038e9b47c6d86e0ed1e1ce3371c06d8e5c9cb46b358d66b01af24dad20e5c9ad6935a5ab5216b93579235aa6b2d56a423c6d9b41f909d26d9b1b626d8da6b60399ce1b34e68e66c0eb35a46b5683699b631ab535a13736d0f05b369ad3686cd9b409b638e70db1c7382d6a56d4a41aab65d254365c9b2e46cab6546ad48b59b1b68e39c35a63659ce286cd669ab506b5693686cd70db0dc706b4d68da6b50b66c46cd58d6c364da6b46cda0d5ad31da70359c66cce350da74749d46ad60d99c6b5136c6d86725b4da369d0f3839273334baa643a5c669b360d6a9572a1b2e4d68d56a356a44
  decide +kernel

theorem part_lllllrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e6ce87839e70fc0da37453c66b986eb60e767037878dcbce00dc9d4e8035729ae7443d67e838ec5ba3811fa8a0d99a6cd6a78e39399a0e6d60db51b83751c721b336639c678e1b2e47358e9b683936794e5d06d8371aba1a73570dc0738d36636cc73a1b46ad26ccd06e5a26ab6c787386e388e71b1b86cc9ae58d5cb0d5731b43671ce0d9a4372c9ba6641ad54cd366c0765c98eccd07c716395b536a3742c379940
  decide +kernel

theorem part_lllllrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrll part_lllllrlrlrlrlr

theorem part_lllllrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x78cb9b99a6a1ba1b383ca5e2e6e1b1c8da7616cd68ec21e572916ab6c71c9cb1b638b943aa88
  decide +kernel

theorem part_lllllrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrl part_lllllrlrlrlrr

theorem part_lllllrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrll part_lllllrlrlrlr

theorem part_lllllrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d935a2
  decide +kernel

theorem part_lllllrlrlrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d99c8b5a4d99d33969ac367274d8e36c60d9b435ab1b946c1ab95a9b8adc515b54a1d48e6b86e8763e0f1b3361e399c0f4e36c1b98d671b0359b346b4d69b40738e70e9c366ad1b6361b2e4359a731ac6cd9b0e783986ccd6d186b4d69a35ab481eca7545355ae4a1ab53656ca26ccd9399c8e5c9ad1acc371cd86c6cda386ccd5a635a0d6c6b39835a6b1d2e87360d669b334d346cd586b4d686d4e360d9b15b4a6b53856b29ad2b50d5a6ad10
  decide +kernel

theorem part_lllllrlrlrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x798e8d376c781b683666cc7363371c365c86ccd9b469b3630749cae59a8d9a6c9b36ad0dc36c70db19cc0e75039c73c1ba370d39ba1b81ba370d939bb06ce6c0d9b1b39869b4da6c36d01cb9d8736a1b23761b873626b58d9b0d66b1d3836c41cb4a7c3371b8738378768726e6c3b0ec43c6e1e3e81bb0ec738d71b80da6d8366e1cdac06ec3a6b660db1d3a1b58e6c0dc6d86d36b474d680dac74e1acd635c68e71b386b606cd8d9ad073635a6d30d9b4d5a80395ca5b33663b176206cda34e6d1b0d9730d9b619b68e1b2e435b1acd9869b3631b35a366ac34dc60d54dc71c9a9b4e39351b4d69ac6b534366c366b61b60e6b471b638366c6ad359a6a1b361b3668db06da38d9c06ab967280
  decide +kernel

theorem part_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlrlrrrl part_lllllrlrlrrrr

theorem part_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrrl part_lllllrlrlrrr

theorem part_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrl part_lllllrlrlrr

theorem part_lllllrlrl : start.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrlrll part_lllllrlrlr

theorem part_lllllrlrr : start.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74d5c93aa3935b31aa6b663667246ce0
  decide +kernel

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrlrl part_lllllrlrr

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab668ec5c9d339c18d6c8dccd24d9b1b361cce70d6c31b34d68f2661acd9b0e71cc7339870d5ab03ad1764ec8eccd8766c0d85f26b6337466c1b1ab6548daa5d38cd699a35b4c728d8d715752a426b3d2e936136a3a995798e8d9cb6875a0d74e83669b361d2e63636a9369c6d54e0d51ab5437626d1ad2d9b14d74a07e19e386d5a2748d54d2dc669b3631d68b651ad4ea3546ad374c363957544d9b1ab8d0d536a558d5511b4ce98d541ad93635935a9b46b4d82dd16a69a9ab4d68d584d65b3236559369b46cd8733585ad4da29b33698d6c2d69a6ac51b34d4d9b0b4d965aa80
  decide +kernel

theorem part_lllllrrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cacdd1b1728dd1c5ca6b95359aa8e6d0b6710d6a9acd9c5a82d69b346d84d6b46d85cc9b38a6ad35a35a6b0b66c4d9b1472b34e6b1b859b38a16b4da23a6b473a16ce26b4d68d69ad0b66c46b4e8da62d9b135a6b46b4c5b3621b32d4e9ad1b16cc8d569aac16cd35a35a6b426b4d6359b0b669366c5359b1b3169b34a3669ac59b2a6aac2d69ad10
  decide +kernel

theorem part_lllllrrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cb4d9ad8da176235a769b0bb10dc6c5ca6b6366c3a6b582d9b11d38e9d82d9b1366c6b61acec58e9676285b3620b669b346cd36684da6c6cd36685b3626b4d8b46cd69ad0b5b135a6c5a1b34d68d69ab42d9b1366c535a6b46ad35685b3626cd8a16ad4d688d69d8b91ace9686cdb1b60bb135a6d1acd4d6a16cd88ed3a17626d3635a6b42d9b105b34d6c3669b3426b69b0bb1366c5a3ac5d2762d0d69ad1ab4d685b3626cd8a6b4d8d66b0b66c4d9b142d5a9ad10
  decide +kernel

theorem part_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrllll part_lllllrrrlllr

theorem part_lllllrrrllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x79ae6c1bb06eccd83d06cd8e733791b06cd8d6c0d7a2366c6c6be1d35a6b41b1ec35a6b4d68360d9a6b41e3ad103ad15ad29ad69d382bad3614d5a9ab994738dc15ab53b195d9b0ca39c730a0
  decide +kernel

theorem part_lllllrrrllrllrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8cdb91366dca379c40d6b34d86e71b03e46da0e9d86c6c6ce626d36668db0da46ccd4e66b04d5b3363635919d5ad1ab5826d5993b21d52eaa1d54ba235cdc1e61cd1f18ec378706b3968d5b26ce60d5ab64d5a0d9b36a1dc0e65b31b0d699b49d9a6686cda9b43b341aad3669c81ace8d5c3571ac0d9a74e26cd1ad49b593a3a46ad4d728d5a9ad50e71cc0
  decide +kernel

theorem part_lllllrrrllrllrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7669b361b4d3678e1cd03b361ad35a3a7503ad636cd076343b3635ce0d9b1d3b0d1b3a60738cd9a9b1d4e0759b31b93639d89b40e9c9ce3700d9c6ce61b36c1ad36c6cd836c1b35363598dad1ab5306b6636b436b470da746c7a3074e8e639b1367931cd8d9cc0d9ad31b3661b49ad366b0d9ad0359a6cd86b361d33a70d666c0366b1b336686b4e66b341ea741ce2e711ce3a743361ccd99a3a6b4cd83a6acd1b583accd0d6696b534c3669ab58d5ad06741b6a3638d5a8d99c356b4c769c1a6b540d9a6cd1acd3b19d886b34da699a8d59b34c1b35366ad0d6a6d03ce1c73475a6b50e3e1a1ce34d63668d9ac6b4d66b41ad3a35a9d41b33c474da33606b363971b0d66c72e3606b535a8d6a6ad4366c0
  decide +kernel

theorem part_lllllrrrllrllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllrllrllll part_lllllrrrllrllrlllr

theorem part_lllllrrrllrllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e4ce63acd8731e8d1ec39c39c1acd9a3669b4d0ed4da839c58d69b19b0e66c6f44e37589d0759b31acd606b4d68b661acdd0cd80d6cd8d9b06b34d9a8d66b1b35a0366c6cd8d9b0f166c762e3606d5a8d66b80da9e619ec34d8e99d30d99d68e1d6686ab59a6b06ead0e86e8f43d3a01b99a6c371b0dc99b31ad668dacd01ab666cc6e36366c0ea6a6cea7500
  decide +kernel

theorem part_lllllrrrllrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllrllrlll part_lllllrrrllrllrllr

theorem part_lllllrrrllrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x79bad36073b5ac06b70f279c0366c6b3366b61b386d8c6ba370d603be8363d1eb41ce06b359b2bc5035cc5b363cc760d69cce701b6b0cdb546da80
  decide +kernel

theorem part_lllllrrrllrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrrllrllrll part_lllllrrrllrllrlr

theorem part_lllllrrrllrllrrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7672a3a35936746b35835f31ec0cecd8f187701bb11cb5d98f21ba87523b878e70749d3ad3630ec79c0d9acd98e60e9d47683a71d6109d3b0f1c3636b924d535b1b61aec58d6a1374ec3a760761d9725ad22729d4e3d2b94756823699a5cce48ea9997568e39246ed87687383768c8e76707636c3a7541cd9c1cf1c738d1da78359b380f199d876333ac1aceb0ea65d503ad63e19ac1ce39c0798b6c668f3266cd837936866b3a363647b19e43b0e71cc0366c59b362c6cd2cd9a586ccb36694d5a80
  decide +kernel

theorem part_lllllrrrllrllrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b98d8fcc1e1bb361d9b03d7301cf23636b9c3a1d6d360d99cd8d86b71c07a4f47663a01d2b9c4da399cc6d85d3a3a7426c3a66add1e1380
  decide +kernel

theorem part_lllllrrrllrllrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b8e39d661b835a6b30dd9b0ef0dc07ccd9b01bb363ce1f01bb1e700de71b83dc3dc83ba1c01d761c3b61b3366ce0dc0f4c7cc36cc740dba3790e4e6f286e07633b1e6c0d731ba1cf235b41b26d8e67931ad728366b6006ce3786e0e66d3835b18dc71bc370e6c1b33a6d1b6074eb30dd035ce1d16cda635cc367037d701be0733f21f601ae6746e236cd3a07a8e35c8d86d6cc6da0dab58db0373d0c3a6cd8cdc4d9b383566c9d80e9b6339399a3699a6a1b66c69ca6b4d340eccb531d61d6381b8e371b0e99b9e13a0d69d0db1d1bb1d83a1b58ec3ab6635c2e9c47c581b36035d196b6a38e46ae991ce33718d36c756a1a73aad43706a80
  decide +kernel

theorem part_lllllrrrllrllrrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrrllrllrrllrl part_lllllrrrllrllrrllrr

theorem part_lllllrrrllrllrrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrllrllrrlll part_lllllrrrllrllrrllr

theorem part_lllllrrrllrllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed87875a6d83d80eb4799b3606ed81d3b363660dd681d9b1b361d33789d03b38dc6c1d98ecc3b347a71726b00f336635cc1e6730d9d3a03b36366c35eb9826d1cbe6613681dec1b1bb0f603b31d47b176268f62e93407666b1b343ccd86ce9c00ebc61ba33636ce366c1b1ba4d80f5b0f5a0e86eb3438f463b3635b0d9d31876c70e9c75a381d69ad0ecd1b360754d726a81d68d69b4d8d9b00
  decide +kernel

theorem part_lllllrrrllrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrrllrllrrll part_lllllrrrllrllrrlr

theorem part_lllllrrrllrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lllllrrrllrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lllllrrrllrllrrl part_lllllrrrllrllrrr

theorem part_lllllrrrllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrllrllrl part_lllllrrrllrllrr

theorem part_lllllrrrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllrlll part_lllllrrrllrllr

theorem part_lllllrrrllrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7c71b5a6e0e1cce5e3a70703ae51e9c2b6b4d853556b535a3670a0
  decide +kernel

theorem part_lllllrrrllrlrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6e6dc6c73639b00dbad903af8706d359b398e63761c9e301e8d6e57280e6cd8e66c3666d3606b4d99b34356a6b5a07366cc6b98366b46cd81ad8f4e1c731d69b0d8f861ce33635a366c7336686e61b4d8c73a336035b34d9b06b2d66366a6b3580da6cd366c3669acd81b5a8d69b4073366c366ce0d6cc743666b4d86b66a1b4e0db1d1d26d3639839d86e1dad9836b636b40f87701cd8d8f46ce1b98dc39721b93581ab4d8dad1b19b331acd83671cad8d681ccd35a3c669ad0d99b346b34f46c66835a9acd46b359a81b38e71b0d99b6360d99acd86b660d69ad1ad35a86d3600
  decide +kernel

theorem part_lllllrrrllrlrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d1ccd9b0e7606d6c6c1e678e0f1d361b7075b0d674e60f1d81e97383c39b3635ac35b51b681cda66ce00f46ce37618e9bcc601b363d1ad98e8399e43746c73671bd30dc0da6c798e8d35b38761cc3574b06ccd6a6c06cd8eb6706cd9c35cc00
  decide +kernel

theorem part_lllllrrrllrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrllrlrrl part_lllllrrrllrlrrr

theorem part_lllllrrrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrllrlrl part_lllllrrrllrlrr

theorem part_lllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrllrll part_lllllrrrllrlr

theorem part_lllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7d3b07c1ec4e8f20d9a6b66c366c3e18db34d9a1ad9b075a3b403ad1ad3a5d8a0e6667a71c9ce39c0ead683ad61da0748
  decide +kernel

theorem part_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrllrl part_lllllrrrllrr

theorem part_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlll part_lllllrrrllr

theorem part_lllllrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b9c69b8e1373348e4dca9b6694736a0b5793b09ba46ecc49b64da8de6326baa417b276613d93b3608e9e90ecd8e49d9b1b244f4a7b14753d28766c7314ecd8d98c8eaa755026d36364b9c6c6c91ce32ea7551b1c926cd8e9b0d9b0bb1d1d3a1b361366c6cc6cd85d38e70d9b08dc6725d38e70d9b09acd2e666904da71c96b34b6669363648d95b594d8d24bb2d3b0b6711e9721d9a5a89ec568f4ae50ecd8e62d47556a05d66b1a8eb4d6827638e4bb3344755638e4bacc49d69ac32f3893b3465d9a48ecd197992752d05d538ea63993a751d309d4b4cd2d51d4b4cd2d524
  decide +kernel

theorem part_lllllrrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6acd68db1b16ce26b2d0d9b1cad35a0b66c6b4d61ad9b04d666b4c6cda616cd88db346d66c1b4db3605cecc37509b3636a6d0b91b6a6c5e26c36cb6362da6c4e5a0db32e64d61d9b16a0bacd87b169b0759a3b362d4d813669b2d9a365a176a6d421b6b4362d9c4e5c9723ac7561c9d8f2ac39d816d699cc217a98b4d68ead6356a169cb435a6b476a750b4d6826b6336ac743699cc2e751ba10db361c5d8c9b638b946b2d93665c8d369ccb46d82e669a6cd842
  decide +kernel

theorem part_lllllrrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cdb0d34db46c4e5d2672e48e6c6cd61c9b26cd3366c630d5a4b6717326cb46d636c6cd836d8393736686d868da9c6b663a19ccea6306b358d99cc5b32135a5b26b61ad2d86b25ad34d969ad0d666ad08da6ccb591cd699a687362735639b4e3a70d350e6c735681ab51b34d366c6a35a6c6b635a0d873669b1ac6a6c8daab50daad12d5b363511cdb0d2d72496b358cd8d6970d648d9b196cd8c92
  decide +kernel

theorem part_lllllrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrllrll part_lllllrrrlrllrlr

theorem part_lllllrrrlrllrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3b0dc2dc71359ab1ba38b94d9b1d85b63886b635672b416b63672b0dd08d72b1b37465ca1d385d3b0dd09ad63678b43a7582e761b13b1d875a3ad074cec7605b3b1d83673a08d9d8bc46b37319d886bc968dd6485ad63672d0e9ae9609dad366c17d08ed35a6cd82f66843d9b0bad8d9b04766cd85d9b1b36083ad8e2f191db1974c87671b1b84ecd8e63673082f8b47c5a1f4d85a3d9b0b41d58eb0f36362e51d9b1b61738810d996a6ce9d0dc2dc711ce33662ea71d4f28726e39e590e7042d9966f4362d9c474db0dc2d9c4eb475a1e8eb41738e621ae658e5673d0dc2d9c410e566da38b6646cb92dac9b51a736a8d842
  decide +kernel

theorem part_lllllrrrlrllrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3a7196e323738c8e4b5ab1b37196a1d384d9b1b1a5ad366c36c26ccdc34d359b386d861b64dc8d92d971ccda1b26a1ab525b5a38b94dac71728d9b1b39686b63685ad8d9b0dd826ce8d69b60d99ae0d3666b8e86d984359ac6cce62db19d8c423738cdc626e7191c96b69d8636d2369378c9bb1d846d4dd20cf1c66d91d8e8dccd06b89d4ea3b6c3d0d1b9d8786a0e71d4ea06cb435b98c6b586ea49759b361b23b34d9a366c35660ea9d50eca9d5448e665b39c34923656cd8c92
  decide +kernel

theorem part_lllllrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrllrrl part_lllllrrrlrllrrr

theorem part_lllllrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrllrl part_lllllrrrlrllrr

theorem part_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrlll part_lllllrrrlrllr

theorem part_lllllrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d3a3a760d8d9a4b5d8c6d1ace968d699b04e9d86c6c6e39496cd8d6c3a56a74b926b4235b25b2d923b275b1b06ad46cb64d6cd8361aec91b8d8db12d5ab64496ccd366c6c33556c35a5c356d45d124b666cd8d9b05b366c6b609ad3635a6c2d99ad11ad9b1b0b5b4d84d66cd85ad88769b0bcc4d6d85d88e9749d98bb10e71b66c3b05b3b3475a09b34d9b36360bd96cd046ce4d9ce0b764ecc10ba59d8b1acd61ec2d3d85a3969e8b4135a746e9386dad1723b0ed3b09d05ccea7c54235b26c6b4b926d36365c9ad05b363a64d9d4e084
  decide +kernel

theorem part_lllllrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb744b5aec743684d74e866cb4d9a25b4e35b1d86b1b35a760235ad92366ccd366c1ba1bc925d2e93b26a76988da3d19ce25b3639c4924bcc5d26ba5d8ec1bb182ed3611d2d3b4c5d886ec760dd30d9ec70bb11ba7442e9c6cd6366b04d6762d1ace9687a4e36731b0b66cd8d9b04d9b1b361e93d8ec0dc16b636c366c235b2766c16ccd93666cd8216cd8d9b0eb635b05e626cd8d8b66c476c6d0bb1366c5ad8823a5b49ada705ba36363a5d924d6c6d1d3a2ec76135d2084
  decide +kernel

theorem part_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrlrll part_lllllrrrlrlrlr

theorem part_lllllrrrlrlrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d36c35a6cd8336c6d68635a9b19b36236c6d86cd8d9b066ce366c6cd831b33668da3369b18366c66ce272ccd46b9a8da7636683366da84da6c76a19ccc82e7169ac6cd66b42ec4e6c586b4d63969ad04d69b1acd3586b4d8d5b1ac16b68d6c23a71b36366c19b366c6cd826cd8d6c358cd66d1b11ad9b1b360ceb636c136c6c6d9b066ccd8873b193763c343b1b361d3966c0ce746d98db34135b46b61b56cc19b363d08dd8e8e46ec5d8874ed47869b0e9d33a4d606738db361b66c09b363670da9b34d9b033669b56cc105ad69ad0bb1366c5c8ecd85a6b62d0f56a1726b47ab5a0b93e1682732cd6358db346c66c6cc39999b1b31b363b50ce8e702da9b51b536a10
  decide +kernel

theorem part_lllllrrrlrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x763b0d8ecc761ad8ec0e99cc7633c61d334ec676302d9b1ad86b358d9cb04d9b1b361cb4d63b19a6b05b34d9a35a23a5d8ec1ba61b33b19d2366cd05b4d8d9b1b3609b36366c3b19ca6b1d8cd4d582d9b1ad1ad10
  decide +kernel

theorem part_lllllrrrlrlrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrlrrllrl part_lllllrrrlrlrrllrr

theorem part_lllllrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrlll part_lllllrrrlrlrrllr

theorem part_lllllrrrlrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3635366c6b43a8d696c366c6a746ac3599b466c4d9b1ad1ad8da19ac6cd8d6366c6b43ca39996c1b4d3670dac783358d59a6d619ad02
  decide +kernel

theorem part_lllllrrrlrlrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ba760e3b391e13763b07a741f587c0f90f1e03d3a2d4761d9962763b0f34cb1d603b19b1cd273398d69cd0766c6a3ad8d680d6c9d8e391b363993b3340e5ad9a1aec1b4d61ad36989d58e391acd8d935a6c8e84dd8ec1d1e638ec7a07a638e9c7381d8e8e9d0d9b06cd8d66d0d9b1b360ece186ba786c35b360e9c731b360ec7466d873361b36366c1d9a306aecd875a0dd8e0d6b64ecd81aba760356b2738e5a351b53a6c683768e1b46eb4768378c1b36698da9d68f0e66340e9c731b360d9ac6cd86ad9366c1b36366c366cd81e630dd987ab5a06bb1da073d0753ac6cc68dac1ca6cd8d8d98d969b360c0c
  decide +kernel

theorem part_lllllrrrlrlrrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrlrrlll part_lllllrrrlrlrrlrrllr
