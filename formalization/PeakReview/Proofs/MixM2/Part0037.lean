module

public import PeakReview.Proofs.MixM2.Part0036

/-! Mixed root 2, leaves 651182 through 669086 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrlrlllrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e70f383cb9c78e1cf301ce9c6cd8d9cc03ce1e673c3e0e71e3c00dce3c783c78f01ce36c6e0f61c6d8db039a734733626cce68e641b3678e1ccf1e03678e1ccf1e0733635939a731b3481b8d8e6731d86ce63cc0e6731b98798f381b38d96c835b1b61b38da399b1b606ce366c399b1b60d9a6ad87501e787c0f46d878e1ccd9a3399cc60d738f1e0f31e3c0738dc783c71b360e69cd1ccd89b34e68e640dce8f30f1e07c787387c39c0eb4ce6606e36399cc761cce63cc0e5e38e63c71ce06ce365b200
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrlllrrrrll part_llrlrlrlrlrlllrrrrlr

theorem part_llrlrlrlrlrlllrrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x79633635b26c6b4e89d334d0eb27474b365c9350ec66c765a33a61d64eb23b2d27a40
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x79c783761f389b71b1078f9c41dc6720de19e370e67383c739c06ea39e643b71b84d9733620dc6ea1db8d89b71b840d738d8dc603f605db1cd87381e766c6d846e38cdb2d9a21cce338e67319ce287ce239d9b1b610de47338ce06cd8d68d9b1ad01ed43d9b836cd80f1ee6366c03b636c369b4366d1b3603d273b0dd83670d5ab648e71ce1b361ce2c36731b361b2da29b3635a356c94371e1b1b65b311ce39c3670d5ab64874ce636639c5366c6cd86cb68a0d6a66cd3500f38e1e713ac3b728db38b71b10e6e56ce207b19cc07e23ece23d6473ab483c7ac8366c6cd1b39b00fc31db47361cec079dc6c73611b8f0cdb2e66887338cd8e67319ce287b388d9dc6c73610e75a47338cd81b3635a366c6b400
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrlllrrrrrll part_llrlrlrlrlrlllrrrrrlr

theorem part_llrlrlrlrlrlllrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7e7860bb999cc1e787c0f46e6c1cf0733663399cc607c4f38e1e71720db8f3839e0763ce0f1e703b2e64075cce3999cc0fc27cb43ce3c1db176200
  decide +kernel

theorem part_llrlrlrlrlrlllrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrlllrrrrrl part_llrlrlrlrlrlllrrrrrr

theorem part_llrlrlrlrlrlllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrlllrrrrl part_llrlrlrlrlrlllrrrrr

theorem part_llrlrlrlrlrlllrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrlllrrrl part_llrlrlrlrlrlllrrrr

theorem part_llrlrlrlrlrlllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrlrlrlllrrl part_llrlrlrlrlrlllrrr

theorem part_llrlrlrlrlrlllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrlrlrlllrl part_llrlrlrlrlrlllrr

theorem part_llrlrlrlrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrlrlrllll part_llrlrlrlrlrlllr

theorem part_llrlrlrlrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f91f5818fc2eb07e23f388f51bb20f1ec839c66cd367007f85ce301d3636c39d4764ec839b1d4ea03f417ad60f35a43e87a07e4c74ece11f483f0b66c3d64d398765ad3a266d66b44d06c39b4731ad35a1cd23c9eb269cc31cb58eb47a103aacd1d69ad156b2d300fd847a3f898f58c3c1da69d00f1c66ad46e39c3a7439c760d5a86b4cb6669ccc475a33b4ad44d6878f0cd9b0e66663ad19a0f95ca1747a8b1ece3666c276475a4bd491e53a3ad261ab35a83b21fa98b561d41acd68d6686aacc7b1563e32aec5436347938f4ab1986cad50
  decide +kernel

theorem part_llrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlll part_llrlrlrlrlrllr

theorem part_llrlrlrlrlrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x75a3ad0b937514daa95a8ecd8761d1b275a3b342e46ab94cd95a2b5cad250
  decide +kernel

theorem part_llrlrlrlrlrlrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cecb9c68756a174d9b3836c8dac6d41b664db1b61e3c1b38d86cd68d9b4367386ce70399b1b036a9d8f0f18e66c366c6d8739c37306b6036e370f1e0d99b306f1e1e31b2d980eb47a1b2d91b34753ae43666cc366cb900dccb56a3672ad691a9b958d87540
  decide +kernel

theorem part_llrlrlrlrlrlrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6db38e70e71ce1ce06e71a74d06ccb69b1b4da1b38da6c1ce39c39c7380d56ce3670e71b3835a6b406d9b1ce1ce39c39c0dce34d731c81b66c64d8e6b4c9a36cd86d1cd98da036d534daba2636a9a3a839b6362db1b46d8da1b4da36c6d06ce36639c6ce0369c5b34da63671b3436a0e67386ce616d8db0dd31b90db1b46d8db03666c9b336606b4d68b696a6d336910d996d36369b4366c6d360e71b38738e701ab671b38738d9c1ad399a06d8d8b6c6d1b63686d368db1b41b38d9a3671b380da716cd3698d9c6cd0da80dac99b278d934db2606da5a9b56b44d36910
  decide +kernel

theorem part_llrlrlrlrlrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlrllrl part_llrlrlrlrlrlrllrr

theorem part_llrlrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlrlll part_llrlrlrlrlrlrllr

theorem part_llrlrlrlrlrlrlrllll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7c787364e6e21e3c39b1ce6603b3707c6e06d368d94e66d1a83ce3726c371b1cdc4dc81dc6c3b8dc0d69a9b4d356903e61e1f06ccd968cd9b3187339a3399cc63647ce0f60ec6cc7636683798f381e3cc6cc0d969ac6b29ccb4d968d50e69d346b64d89cd39a35691b20fb0e63c70770f8366c66c1dc6e1cce6878dc399cc0ee370771b81ad368d694d96a81d9b0e666c63e61b61e8f06cd9a3361ccd9a3399b318d90355ab166d29aad46ab5356a56359aa0ecd8766c1b51ba89b5a39b3433646aab4d56a561b38d9b0e7139a9cc6d1b88d9a6acad070
  decide +kernel

theorem part_llrlrlrlrlrlrlrlllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7ccce60f8e6c39e078f0e66c673398c0e9ac7999cc3999cc60e7666c1e4e58366c5a6b362d1b351b34d9a399cc0ec66ccd9874cc766c3b0d56b4c3ad1d11b34d9a1ccd9b0e66c36686b5690
  decide +kernel

theorem part_llrlrlrlrlrlrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrlrlrlrlrllll part_llrlrlrlrlrlrlrlllr

theorem part_llrlrlrlrlrlrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7763cf00fe380eb335a6b071da8c78d9b0e6c3a36699b3631366c6cd8736366c19aad69887669ad1b30ed0eb4d366987837166cce31cd8d9b0e6c34d9a66cd8c40eec361ec61b34e568d9b1b2cda940ef63b80df31e70077ce1e701bd9b0ecd801ccd8d9a6b46cd8d9a16d49acd3669ad0b0e6b561c9ce3711b36366d0d9b1b360d35a66cd31366c6b46cd8da6c16d5207ce1c7630fd1e83c3d4eb41c0d65b34d40
  decide +kernel

theorem part_llrlrlrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlrlrlll part_llrlrlrlrlrlrlrllr

theorem part_llrlrlrlrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e66cd1ce366c0f3879c1b543ad8d9ac1e63ce0e0e71e38d87c38ec6cc78e06b4d3569aa1b4d8e56939a6d1ab39489ccd9c39c6cd835aa35a6a6cd35910f38dc9b0f1c78d9372079c3b37035a69b34d641e66cd1ce366c0f38766c1b541ee0f60ec6cc763660f98ee078ec6cc0d969a9aa6cb4d968d439a7346cb27339a3591c8e71ce361ec38ec6cc73606b4d4d669ac86d36395a4e69b46cb3652303599cad4d50ea75a166d29cab475a3b342d936a6d6858d56a55ca84
  decide +kernel

theorem part_llrlrlrlrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x79c7633c61d8e71d8c0f387b06cd35366c6a0f38d9b0e71e336079c3ce0d699ad3540e7866cd963399cc61cce6339cc634738ec6c763660f47639b0365a69a9b2cd968d439a7346ac9cce68d91c83ce9c39e078f0e66c66ce6307c71d8d3c721e3c39c73640f3879b06cd8d4d9b1a81e66730e667318f1e1f0733658ce6731873398ce67318d90356b259ca6ad1ad3362d355ac58d5a83b361d9b071b89d68ecd0b91aad356a54766c3b0d56b4c3ac744ecd8766c1d1ba88d9a6ab418
  decide +kernel

theorem part_llrlrlrlrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlrlrlrll part_llrlrlrlrlrlrlrlrlr

theorem part_llrlrlrlrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7786f380eec379e00d9b1ccd68e71b342e4d96b35161da8ce639c6cd8738d9b05aad69a26cd35a366c6cd0b903b361d9e306ab5a6a0ef3c0f701dec7606f4ec01b34da95a8d9b1b3359a8b36a50799b0f633983a0
  decide +kernel

theorem part_llrlrlrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrlrlrlrl part_llrlrlrlrlrlrlrlrr

theorem part_llrlrlrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlrlrll part_llrlrlrlrlrlrlrlr

theorem part_llrlrlrlrlrlrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f376e1dc06f8e371b83c6e36c00ef398ec00ee707e71c0be3c3c1e2d9b075cc730d9b3607938ea6b03f8781b3b1e1d8e63987366e0e6cd836c6cc6d8c078dd8f0e6673301e71ce0f638ec7039cc6d8738b1d8d98f1b30ec76178e20f38e706ce67381b3563566ad40ee3c1ec71ce078b39b31d86ca1e71ce0dce39c0d99b35400
  decide +kernel

theorem part_llrlrlrlrlrlrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7cde6e1bc1cdc39b8036ee370de1b8039bcdc39b836e1cdc01cdb9b86f07370e6e000ec7e38e780d9736c39b660e6c736c0e6c7361cd8e6c03b9c7381ce3c2e6d98736cc1cdb30e6d981cd8e6c3c6c73600fc706b9b1cd87639b073639b0e71cd807ce3c70365cdb0e6d839b8736c0e6c78d87363c6c00f8f0dc6e07370e6e0e6c7360e6731738e621b969cce4366c69b541f1c6e37036e1b87370db81ccd2e67310d9ab5a1b353a48771b86e37039b1cd873639b0763b0b9c4373398e67306cd696a0f38dc39c7381cd8e6c39b1cd839c731738e7086ce5a73390e969b5400
  decide +kernel

theorem part_llrlrlrlrlrlrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7cddb87c1cdd839bb003bdc3e0039de38e71ce1ce03f186db1cd878db0738e6c39c738036f1e1ce39c39c03b8dc1bb0f0d876366c66c1f1e1e3c0e71cdc1ce39c1ce2e643ae4d721b363356a0798db0ea6cd83e3c3c781ce70f0d875c9ae4366c00
  decide +kernel

theorem part_llrlrlrlrlrlrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrlrlrrrl part_llrlrlrlrlrlrlrrrr

theorem part_llrlrlrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrlrlrrl part_llrlrlrlrlrlrlrrr

theorem part_llrlrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrlrlrl part_llrlrlrlrlrlrlrr

theorem part_llrlrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlrll part_llrlrlrlrlrlrlr

theorem part_llrlrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6dfc42e9d86d99b07a3d00b5e71ce83a3c5b3874c8f31d87630770f0eb61e1b1b6c370cf1b347366c135a6d16ad94876a6d0ead683c63c5b4736c370e1b4cb99a6cd101ad9a9b343b361d86cd354d9b1cb9207a3c2e659b26b1ccd83cdc3e0766730f19b36336c60766730d9cce6307b33983a6c1b33662d966ccc4e5a35a63995b33626b4733603a67316ad472d66b0ecd8761ab650d74e88d9a6b43b16b3586b1b3436a81aed38d69cd0767078b5a6d0d9987698ec39c0d6cd96366c0f4785b2cd398e673074e398b56a037a8e2db3361b47a381b996b416d8ecc74636a3556d2b5268d6d466aac0
  decide +kernel

theorem part_llrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrlrl part_llrlrlrlrlrlrr

theorem part_llrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrll part_llrlrlrlrlrlr

theorem part_llrlrlrlrlrrllll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrlrlrlrrlllrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce8ada54
  decide +kernel

theorem part_llrlrlrlrlrrlllrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d5b24cda4d6936cd366899b5a4c6b4d0e335a66d2d3545369572a3b36366c2746d9b131ad35a561d9b31b36704ead923ccd989d0e9ad2b5a506c9b549b56c933935936cb66899b5a4c6b4d0e4c6e2ea4b6950e2
  decide +kernel

theorem part_llrlrlrlrlrrlllrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x76d86d84ecda23b3668db3609d972435b4da2b5b450f63c27b1e11db386d84eb68876731749b4da28369b0d6974b4c4ecd8d9ac27a46d9b3131ad35a561d9b347366c13ab923b336689d0e9ad2b5a506ad1b548e99caab655ca91a5b8e8a3e389e711db1d13d8f08799b16b49b398ba41e64ec8f389f1c43b8dc2d9b1399b16b481e968764ba4cea6764c631e6cd86db04eb688ecd68db3609d5c90d6d368ad6943b63b09db1d8476cd86e704f2da21d9cc5d26d368a0e66ab5a435a5d2d311b7525b2a5b65b24cdd24d44cd672acb655ca92435aa8e4
  decide +kernel

theorem part_llrlrlrlrlrrlllrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlrlrlrrlllrlrl part_llrlrlrlrlrrlllrlrr

theorem part_llrlrlrlrlrrlllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrlrlrrlllrll part_llrlrlrlrlrrlllrlr

theorem part_llrlrlrlrlrrlllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b65b24cdd24d6936cd366c266d6931ad35438cd5a66ea4b53545369572a3b36366cc27a91b666cc4c6b4d5a95a8766cd87366c13b2e48eccd9ac27a90e9ada2b5a941aad691b549b65b24cdd24d6936cd366c266d6931ad350e31b8e8ada5438b56a95a96ad3374969aa2b6a94e5514daa5728
  decide +kernel

theorem part_llrlrlrlrlrrlllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlrlrlrrlllrl part_llrlrlrlrlrrlllrr

theorem part_llrlrlrlrlrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrlrlrlrrllll part_llrlrlrlrlrrlllr

theorem part_llrlrlrlrlrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34d66c2d356cc536a5728d9a6ac6d9363656a16c9b34d66c2d1aad62b6942e4d95a6b1ab52b65395a14d65ab4a56d4a3669b91acd94734d9a3666b069ad4a6cd358da6c6cad0ce51aba2d3569587339a399b30e7318d3594d9a6d1acd46ccd9a366b0726ad4a3b2d919a9acea2d419b5526cd359b0b4d6a58da5728d9a6b1b4d8d5a19b29b34d66c2d46ad8acd950b91aab54cad572b4950
  decide +kernel

theorem part_llrlrlrlrlrrllrrllll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d36c35a6cd839e1366d1b2359b386d469cd8e239c6d8d87331d368d69b360e9d84766b1b56838d3ab66869a0e71b1d38d86ad91ab549b34e66c3346ad92b51b638d98db1d86d30d65ad235656cad4a4e71b1ce361ab646b548d96c95ab5283556cad498
  decide +kernel

theorem part_llrlrlrlrlrrllrrlllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b33670d69b4359b3466b52366c6cd86cc6d2d0f3347ad06c6c9b655b2a36cad0d8d91ad0d9d1ccec1b356c86d8d8d8d96c91b3366366c35ad19b521eac8f650d8d93d61eb41b1b23695a0
  decide +kernel

theorem part_llrlrlrlrlrrllrrlllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b635a6bb06cd9a6cd80ec6ce71c7380ef33b1d80e79c763b007de63b01bccec76007c9d1b4d83db26d01d3a35b3365365c86b71c6ca6cb640eb4c7961ab581e79c73a0763ce3603cf38ec76039e71ce803cce70ec39c7386cd83661f1c738e706d9b06cd80ece61d9cc1b59b0dcb4d81d5a8ead4360374e1b3b0d9d835b36399b01b6371ae86cd9a6cd807f8e1bc7803f980ee738c6d90d6e6639b300e97526cd99b26cb64366ce3718d96c8366b1b3580eecec76039e71d8ec01f798f3806ecec76007731d86d360f6c9b40799e8e0f8e0f2b51e9836b361ae5c9b06b5a00
  decide +kernel

theorem part_llrlrlrlrlrrllrrlllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlrlrlrrllrrlllrl part_llrlrlrlrlrrllrrlllrr

theorem part_llrlrlrlrlrrllrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlrlrlrrllrrllll part_llrlrlrlrlrrllrrlllr

theorem part_llrlrlrlrlrrllrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce3670d637547a86e37506b35a1ae23c9c76ca750e34366c768c78e61b3636539c7286d8eb518d9b1d8c366c6ac6cd8d941ab534d9a6a6ac1b2b6534ce7196ca6c6a26d8e8da636c6d872d4d83596ad239595b2b94a472b4b657298ad96c9474ed3618db1d6a30d6c6c6cd8d583d9c31d8eb36861d398d9b1b03666cd1ab51b3366356a0e719ce26a6c6ac9ce3634d8d694639b1d8c6d86cd8d94da1b63ad18e71e30d9b1b2c6ce36506ad34d9a729ab06cad94d339c65b29b1a88d99a6ca69b3634d968d615acb65698a0d55aa6b550
  decide +kernel

theorem part_llrlrlrlrlrrllrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7937986f07b1c73878f0ecc700db4e1b3b0d9d835b36399cc0376e733606f601ec66d8e718d9b1b8878e3738c6d8e7181b33568e671ab407de33c7803f980eb9ce31b64367998db300e97526cd99b26cb64366ce364d96c83669b35803f0bec3b1d983c7601e4de61bc1f1c731e3c3cc7007a3e3b1ce7183c7960d9cc6ad9473635a80ddb673306ec0799b639c6399b1ce3078e3a738c6b639c60733568d99ab400ec761cf07666cd06b366733446ce8e6760d9ab64366c71b2d921eb18f50d8d9365a56d286e33ccd8e60f363639c6c23b1d873c1d99b341cb3667334435a6a6b2d365a580
  decide +kernel

theorem part_llrlrlrlrlrrllrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrllrrllrl part_llrlrlrlrlrrllrrllrr

theorem part_llrlrlrlrlrrllrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrllrrlll part_llrlrlrlrlrrllrrllr

theorem part_llrlrlrlrlrrllrrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36364e66c6c8e4e5359a9b34d916356cd156d2a399cc6cc9cd398d9b11ad526b929b34d9399b1b2393946cd8d69ac2ea4d356cd150
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b39c399ce0f1c6e361e3c39c6e0399b6c6d84736cda21b38d96cd8c6cb5a41b33763b08e6db1b610d9b1b2d9b1365b36301b668db360e71b1ce36035b1b398738e70e71b381bb23790d9ae4d839b9b11bb21b365ad26d036c73586cb99a03c786f387078f0db66c3a06d8dc3a71b1b6638e981ce635b383669acd60d9b1b29b38d9472b4738d8d96366c6ca35a56a1d541e337383c786b9c0d6c6cd8733639c6c0d9b1b361ab661b2d34d8d99b29cb1ac20
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b398d9cc39c738738d9c0e6d691bc87339749b0736d36c239d90e66cb56c9397206cb593996ccd036c6b61cce70e67381b8e366c3791b86cd98365a9b2d903c71ae7078f0d9ce06b6366c399b1ce3606cd8d9cc365a69b1b2d94d968d60d5b311b3cc366e70369b61b33668366c6cd86cb5986d20
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrllrrlrllrl part_llrlrlrlrlrrllrrlrllrr

theorem part_llrlrlrlrlrrllrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrrllrrlrlll part_llrlrlrlrlrrllrrlrllr
