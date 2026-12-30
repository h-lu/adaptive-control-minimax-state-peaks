module

public import PeakReview.Proofs.MixM2.Part0014

/-! Mixed root 2, leaves 263907 through 281358 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlrlrlrlrlllrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce398dc6c6c39cdc1cdb06e4d873674e0ed0d8399b19cd3631cb935c8d8e5b31ae468395a99cd8d8e63666351cd6a370dc70dc713535a6ad1d35a1b4d86d362686b2d5a4e5696e38e4e5340e5a738c763c3663b1c686cb99366c66cd8c1acb59395a5cad236a6ad640
  decide +kernel

theorem part_lllllrlrlrlrlrlllrllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e639738e0db1e1b638e71cc1b39e0db839ce1b61e39b50e6e00f16cb91ce371c9cc1e370e7839b1b386e2399d8e1ae7078db0db1b0e7181cad358e6669cad0dc71c9b3272b46b9d836d836b86e0db1b86e3837471cc73300
  decide +kernel

theorem part_lllllrlrlrlrlrlllrllrrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6dc3c39c6e386e390db1d1b36c36c6d835b1d380e7878d78e306e39d06d8dce1ae660db26d668736a0e736873a8dc078f0db1b1b70db0e71b8e072e9c79039c72f1c6c3b035c9cb35b06ce3670dc6c6c738dc3606cd368e59a73334356b1acd3599a06d8d9cb36660d59ab51b356a00dc71b31ccd1cb34738e70e71cc371b1cc73341b8e72d839b50e75a1b839b86e1b8e0db471b8e1b3390ec71d38e69b0e6739c3981acd669a6cd8d69ac074ce719a6b1b34e666c0d9accd99acc073396c6e660d9ab66c0d9acd35ac1b5ac06b58d66733936343a6d90e9ab5986ea0e6b646e86e8e00
  decide +kernel

theorem part_lllllrlrlrlrlrlllrllrrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7339b1b839c7636c39b80e7387370739c36e0ec736878dc074e36c6e71b036736b6036731b8f1c6d06d8e6c1b635b26b36666836c6d35acc00
  decide +kernel

theorem part_lllllrlrlrlrlrlllrllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lllllrlrlrlrlrlllrllrrl part_lllllrlrlrlrlrlllrllrrr

theorem part_lllllrlrlrlrlrlllrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lllllrlrlrlrlrlllrllrl part_lllllrlrlrlrlrlllrllrr

theorem part_lllllrlrlrlrlrlllrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlrlllrlll part_lllllrlrlrlrlrlllrllr

theorem part_lllllrlrlrlrlrlllrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d8dcc399ce399a1b8e36c78738e700e9dc5c87b1c35cdc393710739c726b0da9ae4da369b0e56a03b1d86d6b0e67339681bac3765c836b46d99c9ac0399b1ce361e38d68e6e1d86d3606b4cd9a636699ad358d06ab56939696e38b94c369b541b635b0e66b478e35a0d96c9ad336698369ad591b80
  decide +kernel

theorem part_lllllrlrlrlrlrlllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlllrll part_lllllrlrlrlrlrlllrlr

theorem part_lllllrlrlrlrlrlllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ba379839cc74ec3b039ba1b4e71c0da7386d356c86d36a3706d8d9ad0dc6c0e99e6723ccc1d3363731e61acd35a06cec760d69d8ec3581b4d9b0d66cb643569acb95a61b356a0db1b35a1b356a3700
  decide +kernel

theorem part_lllllrlrlrlrlrlllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lllllrlrlrlrlrlllrl part_lllllrlrlrlrlrlllrr

theorem part_lllllrlrlrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrlrlrlrlrllll part_lllllrlrlrlrlrlllr

theorem part_lllllrlrlrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e63730ec761b636c0dcc6d8763a369b0367366c1b39b3606cd6ad0d9ad9a06cd39c6366c736369b40d9acd1b6359acc0d9b4736386cda366d86d3a073668f1b36600
  decide +kernel

theorem part_lllllrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlrlll part_lllllrlrlrlrlrllr

theorem part_lllllrlrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d936b346d868d9b361b36366c1ad4da1b636cd0e7035a669b331b35a36371a0d9ce1c6cd8db06c9acd635a35a69b3583646b63399ce1b386cd9b036666b9835a71cb34d63669ad06b35ac06b4e8d356a6d1a366b51b1b35b236039a6d361b39a1c9b58dac346b4cd3661b99368e6d386b643a9b1e536835c93569b1b38e6365a1ad34e56a6b41b5235c9b469ad4da340
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x738dc369c366d87386d3836b61b4dc1da3673a06d98dc86b58d5b89d383a6b4ec9d0369b039c9cd1a736639c8d86b64e365ccc7039b46c6e386e38e46ad1ae36678e3439ad90d9ab591ba8366b646e86da38395a1ab663999b4e6360da7436a6cb569a1ce0da9b2d661b68736a3703719a728e7271a73938d1b353663635a9b31a1b2d6698d686b33593599acc356b26b41b2d93666c8d6c9b2d90d5a9ab51d35681b34b41acd33719c9cb46b0d9699b4e8ce66340
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrlllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3636369ce4366c7386d4e720dc69b51b364e83696d4c4d6cc6b469ad9368d1b4d5b30dc39ad46c1b2d3946b36366cd0d99ccd8364d999b361accd698723666d87338d8e71ce1b306b35ad306ad8d999ccd36360d9b503a666c9b8ce606ba635cc34d6a6b51a365a39b26c6cd668d1cb91ad49b2d3356a6356a3691aad41acce65b2688
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrlrlrlrlrlrlrllll part_lllllrlrlrlrlrlrlrlllr

theorem part_lllllrlrlrlrlrlrlrllrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b9d8370dba1b0db86e1b8d837466e31b3390dcc6d1b6361b4da3a706b666c370dab1b0dac6e1b6380e678e1cdc1d386b59a36ad0e61b58da34e9d18768f0f1c366cd91ce7303671acd9ac0d6c6d1b387334d58d6733981b35b036669acd63661accd99b31b074e86b36668d5b2d30e700
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrllrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8e373839760d9b1ce1b2d721ab4d6d0399e6687a1b39e0dce0e67386b9c1b638d9b46e80da746e6368e66d3a00e786e1ce8dd06cdc3668d9c6d368da74078f0ec3b1d8760d5ac6ad5a81b636c70e9ce0db1c6e3873390e671d3a39c39c60dc5d3a370e46e39c366e873681ad3634da668d9b1b1b341ab5a68d731b4da0d9b1a6b346b63636680e5c9cce46cd1ad36397273390738cd9358da69b31ac06ce371e0dc71b1ce39d1c839d873874ec39c1b3c8e74369c730db1b58736c1b34d6366039ce1cc6ac6cd986ce70e71ce0e6c6cd83665a37274e874e706cb341acd34d99ac37519b8c73391ac6d363a6c39c73836600
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrllrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e3c71b5c60f47638e5b03c6f287a8e71e1cd8db0e5a0396ce1acd9c686ccd9c35ac1b363c69c9cad0d69ab51cb9c639b1cc39c669b8c8356ad346b56079372c39c6e361cccdc6c6c0d5b361b34dc5c9cad06d4d72b4d00
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrlrllrllrll part_lllllrlrlrlrlrlrlrllrllrlr

theorem part_lllllrlrlrlrlrlrlrllrllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cf1e839cf0371cdb06cd9e3360e6d41b370e6d46e03678e1b987339c69b63a0d9b3668db06b669b40d9ae61ad698db00
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lllllrlrlrlrlrlrlrllrllrl part_lllllrlrlrlrlrlrlrllrllrr

theorem part_lllllrlrlrlrlrlrlrllrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlrlrlrllrlll part_lllllrlrlrlrlrlrlrllrllr

theorem part_lllllrlrlrlrlrlrlrllrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3c36c6c78db0369d1b9c35b836c6dc0366e1b8d8e70e7381ce39d0e747386d6366ce06e35ac6b500
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrlrllrll part_lllllrlrlrlrlrlrlrllrlr

theorem part_lllllrlrlrlrlrlrlrllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6dc68db6342e71ce1e3741cd8e4d9b1b359a1b4d9ac1b48e71b9c36c1b35b0d9b1ce3c395a0da6d601b36371c39c6c9ad98e8d9cce46d60d91ce36787386d383a66ce399cc7334366cd81b3669b401b64b6c56d4d9b26cb436a75356836b10d96973398adb1b6361ad3636366c61b6369c6d381dc53656ca3a9aad506b4d359ad081adc34dc68e666c8da69b4c6b58d35b1a08
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lllllrlrlrlrlrlrlrllrl part_lllllrlrlrlrlrlrlrllrr

theorem part_lllllrlrlrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlrlrlrlll part_lllllrlrlrlrlrlrlrllr

theorem part_lllllrlrlrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3b0bb4ec1b66c738d1b3639c6c0768dab9c681b4e71a6ac237386ce6c6e06d9b0d9b370e681ec7836cd8dc70e6c683b9c3b81b8f0dc6e38738d86e39b4371c035ac738d8dc6c395a86b64e6731b1b3340359b4d87338da6d06cd8e69b506cb6926b4cd69b0d36719b31b636391ab435a666d38cd98d436a4738d9a371c6ce0da761b4d878e70e6d836cc6e40e67319cd398c6b4cd6a60da6725b38ce5346b4d35a70d369ad91b1b8c6da363472b41ad64d6a80
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrlrll part_lllllrlrlrlrlrlrlrlr

theorem part_lllllrlrlrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x793cda3703d8f06e786b986e35a037331b98d9b0758e6ce60e9b33718d97203798793b368e701d3b1c3b1ae61b966b00d9b1ad8e71b06ccd93666b3072cb569a369c6cc66ce39394d60d6c9ab5906cd8db1b435a9b33660d5b272cb56986d36a03ce3c1d86d8e367386e636c1ad8db1b03a71b6369c36c73807c70d9ac3b1b439b34dc6c1b99ce06d336c70d9a69b6360e67386d33a700763a39c6d8d9c371cc1cba731cc0ec6c731ce39b1ce0dce3703a71ce1b38e473339c73006cd8f1c6c7638d83666b1ad335cc68399a729b1acd358736370dc70dc71c8d5a3731b61b63a1b6368e9c1cb93506b3359359a69b334e66360366c7334e71a1ab4d99acc1ad335936669a9a6d38e4e718d60d5a9acb95a600
  decide +kernel

theorem part_lllllrlrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrlrlrl part_lllllrlrlrlrlrlrlrr

theorem part_lllllrlrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrll part_lllllrlrlrlrlrlrlr

theorem part_lllllrlrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cd8ec761b30d6c73b0d98366c7361b3636c1b2da8d96d40
  decide +kernel

theorem part_lllllrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrlrl part_lllllrlrlrlrlrlrr

theorem part_lllllrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrll part_lllllrlrlrlrlrlr

theorem part_lllllrlrlrlrlrrllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce3a6d0e71adc70d9b8db00dce1b3386e70e6e06dcd86b0e73666b435a074e71b0ec733730369adb1b8366c6c1b370e71ae6e0db81adc35b8366c00f26d87339c1e6c35a3b1b61b4d81ba35cc3ce346ce3661e70dce0e71b4d87339c01b4e371b0e6730d6639c6d3872e706cd8dc0d6c6d1b4e1b3986b1acd68d66c6ad9835ac6b4d6835a6b039c7266b1ae70e8e5ce1b07368dc371b0e5c8d9a636ce1b61b35ad0dad81b63a36d86e06e370e71b0dc6c6cc00
  decide +kernel

theorem part_lllllrlrlrlrlrrlllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d78f03c71db0f0ec781b8f0f1e1ce3c07c3bb3883c7d40d9b8e741cd9ce81ce8ec6d4371ce80e733731b41cd9b3668d6c076372f1c72372d03b1bca7035b361ad3969ad06d68d9accd60036f1872f1e1b0e71e38d839f06f0739b83b60dc6e1b60735b4d839b9c0e79873b06d636b60da6d800
  decide +kernel

theorem part_lllllrlrlrlrlrrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lllllrlrlrlrlrrllll part_lllllrlrlrlrlrrlllr

theorem part_lllllrlrlrlrlrrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6f8f03a7678c7980f91bcce03786dc1e37381d8db0d9b43b1d86b639c6cd80e66cd6361cb66cc61ada6399b358d600
  decide +kernel

theorem part_lllllrlrlrlrlrrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrlrlrlrlrrlll part_lllllrlrlrlrlrrllr

theorem part_lllllrlrlrlrlrrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6f438df0786e39b836c6e60dc71ce3a03b3b31d079d381b3a71b0d9b38399d399b0dc1cce6d1b81b3369b1cd836733600
  decide +kernel

theorem part_lllllrlrlrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lllllrlrlrlrlrrll part_lllllrlrlrlrlrrlr

theorem part_lllllrlrlrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e37839be3036787339c39b0d731b986b5b180e7638e71e38738e606e66f19b0d6cd01b8d8e71b4366731dc370e61ccd8d9b0d6b1b1b4e00dda7681db36079c4f16b6921cdc39e1d36873d0db61cdc073b0e9b439d61db0e6d01dce0eda83b272e90ec9e6730dcd8e6c0d5ad203cb9272d92d9b1cd85cd8dc240
  decide +kernel

theorem part_lllllrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrlrlrrl part_lllllrlrlrlrlrrr

theorem part_lllllrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrl part_lllllrlrlrlrlrr

theorem part_lllllrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrll part_lllllrlrlrlrlr

theorem part_lllllrlrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b399b8e0d6c3b4786e370e6d1cd81b371c6e3c035ae471e38d9c738dc0d72d0399a66d368e70dc74c7390e66c1b33339c6c6ce39c346d506b39c71ac68d57333964d80
  decide +kernel

theorem part_lllllrlrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7ce0d6b6c6d03972e71ce361b36701db0f0db1b61b636c369b403d1ece07ce68db03c71ce369c738036c786b5a35b236c6b506e3c369b47381cdd8399d8ec60dc6ce73036cd86cd686b4d5ac8e6d06d8d9b0d9b46e03731ae6686d8dac1d98d6b0d9b2d1ad60e9b61ad8e807368e70e6d1cc366c6cd87334371ce1b346b34369b361b4d9b06cd8d9b06d36730d9b4366d1ce8366c738736360735a36d0da6c6ce0d6cc6b586b58db06b58e8e98078ba6d1ce8399b30f1ada1db06cdb0dc70e6d1c8736c39b439d1d31e340e719e2738d8c72d351b4e6c39b60d9b1b360e6d1b86e361b38e436c6d8738e706d368d9c3a500
  decide +kernel

theorem part_lllllrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrlrrl part_lllllrlrlrlrrr

theorem part_lllllrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrl part_lllllrlrlrlrr

theorem part_lllllrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrll part_lllllrlrlrlr

theorem part_lllllrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d2d92d9ac6cd8d9b06d8d9b0d9b1b381ab6535a9ab506ad53569ac2366c69acd46b326b36366365a365c98d5a9b1ab530d5690d9a6cd8d986d474b95a9ac1ab5626b5356a8c2
  decide +kernel

theorem part_lllllrlrlrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x78adce35a12e9d1763b0ee35a1dc6b40f61b731b86b40db31b635a873a36ad039c7386d39a1ad35a1accd36718d99b269b38e4d0d6999ce3364d435a9b40db361e6d81d8ee06d8d9b1b339c360d9b6369c07635a39b0ea746ad4d681b3639c3669b34356c6b50da71b31ad1b4d8e70d473398e5a39c727286cd8da3636c6d1a3568d99cc6c6ad8d8732d906b33598d96b4c03cf9429e3c2b55ab53451f66d147cca14f1e856d2ba535a366d15ab629ab50a0da56d29ab51b32b665356ca10db3585d89738e639b39878371c73369b0365cc6b586d368d9a3668da66d386ccda61b360d66d3340da6e1b569b03a9ea8f0ad569b32b651b35a14754d6a835a69b4ad4d5a10
  decide +kernel

theorem part_lllllrlrlrrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x763673839b43c6b6399ce06e9b603b47686e366d078f0dc6d80d9ce1b336706b8d61b4d399ad8d0d9b41b4cd26e38e71b0d98dcc6d1b4da1d38d6b31b439c6d8e81cf0dcc6c0e731b469a9b34d9b1a36980
  decide +kernel

theorem part_lllllrlrlrrrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e34dc6d8369c734d86b2733a69cc35a6cd80d9a6cda1ad98e4d6cc6cd80e71ba1ce26cd8d93659b346b35a61b21b39c3535b1a6d33669b0d40d9a6cd1b3359a1b3668d72139b61cdb073399b0d66cd8366cd1ab6607368e6c36b1b61b4db01ba3b38766c0ec7474e7036793cc1d8e372d1d8ec035b1b361ad35a1acd35a6c365cc6c72d3968d60d5b26d06cd9b0d9ab64365b26b3359a686d35b2036763b073399b06bb1c3674cd81ad9b0d6c35a66b363568d9a6b06cd60db361ad61acd69b1b3435b2d006d36369b0d9b46cd8366c6cd86b63636c70399b361b8d9b073363968359b26ccd1ccd68d9cc3670d9b1b1cc1b4d9b0d99b31ad1b3358e00
  decide +kernel

theorem part_lllllrlrlrrrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ec3c6cd9b03d9ce078db1b34d9b00dc7371b36079b0ed836c6d8db00
  decide +kernel

theorem part_lllllrlrlrrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrlrlrrrrrl part_lllllrlrlrrrrrr

theorem part_lllllrlrlrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrlrlrrrrl part_lllllrlrlrrrrr

theorem part_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlrlrrrl part_lllllrlrlrrrr

theorem part_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrrl part_lllllrlrlrrr

theorem part_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrl part_lllllrlrlrr

theorem part_lllllrlrl : start.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrlrll part_lllllrlrlr

theorem part_lllllrlrrlll : start.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b368d9b1b361b0d6b46cd839c74ec1cc730d9ad86cd8d9b0da1ad35a369b3606d8ec36c6d83698eb460d9b1b33616b3635a689b2da91aad346cd3662d99b24d5a5ab48d69b035a66b968e135a5b26cd9b0e3691b8b64d686b334d9b1b4d86c6c8f1d85b26ccce506ad3568d58d5a6ad1ac1d435a6cd475a1d31aa6acd69a358d6356635355acd89aad9469ab531ab10
  decide +kernel

theorem part_lllllrlrrllrl : start.l.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cd366ce3a3983a6cda1cb66e1a36738726cdb0d0366e31b646d936c86d98da361ce366c6c36c8db4c6d0e71b4d68d86d1ccd81ab4d5a6ad06b4d9b0e371b1b8d870d99b316b4cd988d6c673339c6c31ab52d65ad310d6cd19ab6631ad91ad4e0d9b1b361b1b8d8dc6e0d86b4b66691b34d9a38e71ac7363586c35a5b4cd9886cd399ac36369a6b4d618d68d6b19ab6631ad0356b4c0
  decide +kernel

theorem part_lllllrlrrllrr : start.l.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce3634e6c6d86e1b23671b368d86cb5a435b1b39873686cd8dc6b60db06b51b36369ad86c396c83a71cd869b636c366e0d1ce39b0da6d873835ac86ce6366c36c7360dc6b61b8d6c1b39836371b35a1b3636730da6d81ab50366c6b51acdc5c8d66d8b90639b1cd86c6b49b8dc3366691cd8e6c3639b1cd86c3666cc5ad336621b36366c335a4d5a3669b361b1cce70c6b4b5a41cda36c34d36658e6c7361cd873636c361ad2e5a43671b3866c9a6cda371ad8366c3671ce18d5681ad335a9d10
  decide +kernel

theorem part_lllllrlrrllr : start.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrlrrllrl part_lllllrlrrllrr

theorem part_lllllrlrrll : start.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllllrlrrlll part_lllllrlrrllr
