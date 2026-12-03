// Endereço antigo do Almox EsFO: este service worker apenas se remove
// e recarrega as janelas abertas, que passam a mostrar o aviso de mudança de endereço.
self.addEventListener('install', function () { self.skipWaiting(); });
self.addEventListener('activate', function (e) {
e.waitUntil(
self.registration.unregister()
.then(function () { return self.clients.matchAll({ type: 'window' }); })
.then(function (cs) { cs.forEach(function (c) { c.navigate(c.url); }); })
);
});
